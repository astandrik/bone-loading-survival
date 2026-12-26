# Separate read of the frequency projection. Run from package root.
suppressPackageStartupMessages(library(survival))
d <- read.csv('inputs/ages.csv',stringsAsFactors=FALSE)
full <- d[rep(seq_len(nrow(d)),d$frequency),]
tag <- factor(full$group)
sx <- substr(full$group,2,2)
tr <- grepl('D$',full$group)
age <- full$day
stopifnot(length(age)==240,all(table(tag)==60))
chis <- function(i) {
  a <- age[i]
  w <- tr[i]
  v <- survdiff(Surv(a, rep(1,length(a))) ~ w)
  c(v$chisq,pchisq(v$chisq,df=1,lower.tail=FALSE))
}
bound <- read.csv('results/fixed.csv')
grid <- read.csv('results/grid.csv')
variable <- read.csv('results/paired.csv')
tests <- read.csv('results/fixed_tests.csv')
direct <- read.csv('results/evidence.csv')
res <- read.csv('results/bootstrap.csv')
asQ <- function(a) vapply(strsplit(as.character(a),'/',fixed=TRUE),
  function(b) if(length(b)==1) as.numeric(b) else as.numeric(b[1])/as.numeric(b[2]),numeric(1))
# Coefficient of t^60 by ordinary real dynamic programming. Counts allow
# floating error. Compare the tail ratio to the integer Python result.
tail.day <- function(X,Y){
  c<-sum(X)
  m<-matrix(0,nrow=61,ncol=c+1)
  m[1,1]<-1
  k<-0
  for(z in c(X,Y)){
    k<-min(60,k+1)
    rows<-seq_len(k)
    cols<-seq_len(c-z+1)
    m[rows+1,cols+z]<-m[rows+1,cols+z]+m[rows,cols]
  }
  sum(m[61,])/choose(120,60)
}
for(sex in c('F','M')){
  X<-sort(age[sx==sex & !tr])
  Y<-sort(age[sx==sex & tr])
  t<-tests[tests$sex==sex,]
  p<-sum(X>730 & X<=900)
  q<-sum(Y<=900)
  exact<-fisher.test(matrix(c(p,60-p,q,60-q),2,2),alternative='greater')$p.value
  stopifnot(p==t$in_window_x,q==t$through_end_y,abs(exact-t$fisher_p)<1e-12)
  x<-pmin(pmax(X-730,0),170)
  y<-pmin(pmax(Y-730,0),170)
  pday<-tail.day(x,y)
  stopifnot(abs(pday-t$day_p)<1e-12,sum(y)-sum(x)==t$total_gap)
  # Per-day lower and upper layers. Each day maximally favors selection
  # on its own. Check agreement with the single-plan ordered solution.
  cases<-grid[grid$sex==sex & grid$side=='at',]
  stopifnot(nrow(cases)==625)
  for(a in 720:744){
    ts<-a:913
    stepX<-60-findInterval(ts,X)
    stepY<-60-findInterval(ts,Y)
    H<-cumsum(pmax(stepY-stepY[1],-stepX,stepY-stepX+stepX[1]-60))
    G<- -cumsum(pmax(stepX-stepX[1],-stepY,stepX-stepY+stepY[1]-60))
    v<-cases[cases$start==a,]
    stopifnot(all(H[v$end-a]==v$min_joint),all(G[v$end-a]==v$max_joint))
  }
  # Independently allow a different common landmark per pair.
  ts<-720:913
  a<-60-findInterval(ts,X)
  b<-60-findInterval(ts,Y)
  joint<-cumsum(pmax(b-b[1],-a,b-a-sum(X<=744)))
  v<-variable[variable$sex==sex,]
  stopifnot(all(joint[v$end-720]==v$lower_M))
  for(j in which(direct$sex==sex)){
    z<-direct[j,]
    h<-z$right-z$left
    H<-900-z$left
    p<-asQ(z$r);eta<-asQ(z$eta)
    L<-ifelse(Y<=z$left,eta,(1-p)*pmin(Y-z$left,H)/H)
    val<-pmin(pmax(X-z$left,0),H)
    U<-ifelse(X<=z$right,1-p*val/H,pmax((1-p)*val/H,eta-p*(val-h)/H))
    pivot<-0.75*(1-p)
    E<-exp(sum(log1p(0.75*(L-pivot)))+sum(log1p(0.75*(pivot-U))))
    stopifnot(abs(E-z$e_product)<1e-10)
  }
  # A different RNG and order-statistic implementation for fixed 730,900.
  set.seed(if(sex=='F')1543 else 7549)
  boot<-replicate(12000,{
    Xs<-sort(sample(x,60,TRUE))
    Ys<-sort(sample(y,60,TRUE))
    Q<-sum(Ys)-sum(Xs)
    px<-Xs[Xs>0]
    py<-Ys[Ys>0]
    first<-max(0,length(px)+length(py)-60)
    ix<-seq_len(min(length(px),length(py)))
    dif<-c(0,cumsum(py[ix]-rev(px)[ix]))
    G<-min(dif[(first+1):length(dif)])
    c(G>0,Q>0 && 2*G>Q)
  })
  rates<-rowMeans(boot)
  target<-res$fraction[res$sex==sex & res$stat %in% c('joint','twice_joint_less_gap')]
  stopifnot(length(target)==2,max(abs(rates-target))<.024)
  cat('PASS',sex,'logrank chisq and p',format(chis(sx==sex),digits=10),
      'exact subset p',format(pday,digits=9),'independent sensitivity',rates,'\n')
}
cat('Pooled logrank',format(chis(rep(TRUE,length(age))),digits=10),'\n')
strata_stat<-survdiff(Surv(age,rep(1,length(age))) ~ tr+strata(sx))$chisq
four<-survdiff(Surv(age,rep(1,length(age))) ~ tag)$chisq
cat('Stratified p',pchisq(strata_stat,1,lower.tail=FALSE),'four-group p',
    pchisq(four,3,lower.tail=FALSE),'\n')
cat('PASS 1250 fixed windows, 50 flexible lower contributions and 16 score products\n')

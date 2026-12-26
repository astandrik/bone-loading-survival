"""Four figures from exact tables. The companion orx_figstyle is the OpenResearch utility."""
import csv
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from orx_figstyle import use_style,figure,figure_grid,panel_labels,save,TEXT
import matplotlib as mpl
from cuts import data
use_style()
mpl.rcParams.update({'svg.hashsalt':'landmark-dtal','axes.spines.top':False,
                      'axes.spines.right':False,'axes.linewidth':.5,'xtick.major.width':.6,
                      'ytick.major.width':.6,'legend.frameon':False,'font.size':8})
base=Path(__file__).resolve().parents[1]
blue='#155986';grn='#00776B';rust='#BC501F';dark='#163647';grey='#536B7B'
def load(key):
    with (base/'results'/(key+'.csv')).open()as f:
        return list(csv.DictReader(f))
def grid(a):
    a.tick_params(length=2.4,pad=3)
    a.set_axisbelow(True)
    a.yaxis.grid(True,color='#DFE7E9',lw=.45)
def store(fig,name):save(fig,str(base/'figures'/name))
def observed():
    groups=data()
    f,aa=figure_grid(width=TEXT,ratio=.462,sharey=True)
    for ax,g in zip(aa,['F','M']):
        x,y=groups[g]
        grid(ax)
        ax.axvspan(730,900,color='#E1EFEC',zorder=-1)
        for ar,c,ls,lab in [(x,grey,'--','Control'),(y,blue,'-','Loading')]:
            h=np.arange(540,1241,1)
            z=100*(len(ar)-np.searchsorted(ar,h,side='right'))/len(ar)
            ax.step(h,z,where='post',label=lab,lw=1.45,color=c,ls=ls)
        ax.set(xlim=(540,1240),ylim=(-2,103),xticks=[600,730,900,1050,1200],
               yticks=[0,25,50,75,100],xlabel='Age (days)')
        ax.text(815,10,'Window',color=grn,ha='center',fontsize=7)
    aa[0].set_ylabel('Event-free fraction (%)')
    aa[1].legend(loc='upper right',fontsize=7,handlelength=1.9,borderaxespad=.36)
    panel_labels(aa,['(a)  Females','(b)  Males'])
    store(f,'observed')
def dates():
    f,ax=figure(width=TEXT,ratio=.48)
    g=load('grid')
    p=load('paired')
    stops=np.arange(890,915)
    fixed=[min(F(v['ratio'])for v in g if v['sex']=='F'and int(v['end'])==b and v['side']=='at') for b in stops]
    bypair=[F(v['lower_ratio'])for v in p if v['sex']=='F']
    assert len(bypair)==len(stops) and min(fixed)==F(523,932)
    grid(ax)
    ax.axhline(50,color=grey,lw=.82,ls='--')
    ax.plot(stops,[100*float(u)for u in fixed],color=blue,lw=1.75)
    ax.plot(stops,[100*float(u)for u in bypair],color=rust,lw=1.75)
    ax.set(xlim=(889.6,914.6),ylim=(48.3,64.1),xticks=[890,894,898,900,904,908,912,914],
           yticks=[50,53,56,59,62],xlabel='End of window (day)',ylabel='Minimum share in females (%)')
    ax.text(891.3,59.8,'One common start',weight='bold',fontsize=7.8,color=blue)
    ax.text(902.7,52.1,'Start varies by pair',weight='bold',fontsize=7.8,color=rust)
    for vals,c in [(fixed,blue),(bypair,rust)]:
        i=10;y=float(vals[i])*100
        ax.scatter(stops[i],y,s=22,fc=c,ec='white',lw=.7,zorder=4)
        ax.annotate(f'{y:.2f}%',(900,y),xytext=(-4,7),textcoords='offset points',
                    color=c,ha='right',fontsize=7.4)
    ax.text(914.1,49.18,'Half of the gain',ha='right',fontsize=7,color=grey)
    store(f,'dates')
def samples():
    q=load('bootstrap')
    rows=[]
    for label,field,den in [('All days','gap',1),('Joint, day 730','joint',1),
                   ('Joint, start varies','pair_M',1),('Excess, day 730','twice_joint_less_gap',2),
                   ('Excess, start varies','pair_margin',2)]:
        for s in ['F','M']:
            v,=[z for z in q if z['sex']==s and z['stat']==field]
            rows.append([label,s,*[float(v[k])/den for k in ['q025','median','q975']]])
    f,ax=figure(width=TEXT,ratio=.545)
    ax.set_axisbelow(True)
    ax.xaxis.grid(True,color='#DFE7E9',lw=.45)
    ax.axvline(0,color=grey,lw=.8)
    for j,(lab,s,a,m,b)in enumerate(rows):
        y=4-j//2+(.139 if s=='F'else -.139)
        c=grn if s=='F'else blue
        ax.plot([a,b],[y,y],color=c,lw=1.24)
        ax.scatter(m,y,s=20,color=c,marker='o'if s=='F'else 's',edgecolor='white',lw=.45,zorder=3,
                   label=('Females' if s=='F'else 'Males') if j<2 else None)
    ax.set(yticks=[4,3,2,1,0],yticklabels=[r[0]for r in rows[::2]],
           xlim=(-27,57),ylim=(-.5,4.88),xticks=[-20,-10,0,10,20,30,40,50],
           xlabel='Days per original mouse')
    ax.tick_params(axis='y',length=0,pad=6)
    ax.spines['left'].set_visible(False)
    ax.legend(loc='upper left',ncol=2,fontsize=7.3,borderaxespad=0,columnspacing=1.4,handletextpad=.25)
    store(f,'samples')
def anchors():
    q=load('anchor_whole')
    fig,axes=figure_grid(width=TEXT,ratio=.48,sharey=True)
    panel_labels(axes,['(a)  Female majority','(b)  Male positivity'])
    for ax,sex,c in zip(axes,['F','M'],[grn,blue]):
        series=[r for r in q if r['sex']==sex]
        x=[int(r['reference'])for r in series]
        y=[100*float(F(r['critical_share']))for r in series]
        assert x==list(range(720,745)) and 20<y[10]<29
        grid(ax)
        ax.set(xticks=[720,725,730,735,740,744],yticks=[0,10,20,30,40],
               xlim=(719.1,745.2),ylim=(0,40.5),xlabel='Reference start (day)')
        ax.axvline(730,color='#9caeb7',lw=.65,ls='--')
        ax.plot(x,y,color=c,lw=1.3,marker='o',ms=2.65,markeredgewidth=0)
        ax.scatter(730,y[10],s=26,c=c,edgecolor='white',linewidth=.6,zorder=3)
        ax.annotate(f'{y[10]:.2f}%',(730,y[10]),xytext=(-5,5),
                    textcoords='offset points',ha='right',color=c,fontsize=7.3,weight='bold')
        ax.annotate(f'{y[0]:.2f}%',(720,y[0]),xytext=(22,-2),ha='left',
                    textcoords='offset points',color=c,fontsize=7.35)
    axes[0].set_ylabel('Required share of exceptions (%)')
    store(fig,'anchors')
if __name__=='__main__':
    observed();dates();samples();anchors()

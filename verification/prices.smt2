; Independent real linear-arithmetic encoding of Appendix C.4.
; Expected responses are unsat, unsat, sat, sat.
; The last two queries reduce the respective penalties by one.
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const s Real)
(assert (and (<= 0 x 194) (<= 0 y 194) (<= 0 s 24)))
(define-fun low ((a Real) (b Real)) Real (ite (< a b) a b))
(define-fun hat ((t Real)) Real (low t 180))
(define-fun duration ((t Real)) Real
  (ite (> t s) (- (low t (+ s 170)) s) 0.0))
(define-fun gap () Real (- (duration y) (duration x)))
(define-fun joint () Real (ite (and (> y s) (> x s)) gap 0.0))
(define-fun penalty ((z Real)) Real (ite (= s 10) 0.0 z))
(define-fun fu () Real
  (ite (<= x 10) (- 302.0)
    (ite (<= x 24) (- 288.0)
      (low 0 (low (- 48 (hat x)) (- x 37))))))
(define-fun fv () Real
  (ite (= y 0) 27.0 (ite (<= y 10) (- y 34) (- (hat y) 48))))
(define-fun mu () Real
  (ite (<= x 24) (- 134.0)
    (low 0 (low (- 46 (hat x)) (- 56 x)))))
(define-fun mv () Real
  (ite (= y 0) 0.0 (ite (<= y 10) (- y 36) (- (hat y) 46))))
(define-fun Fbad ((z Real)) Bool
  (> (+ fu fv) (+ (- (* 2 joint) gap) (penalty z))))
(define-fun Mbad ((z Real)) Bool
  (> (+ mu mv) (+ joint (penalty z))))
(push)
(assert (Fbad 14))
(check-sat)
(pop)
(push)
(assert (Mbad 10))
(check-sat)
(pop)
(push)
(assert (Fbad 13))
(check-sat)
(pop)
(push)
(assert (Mbad 9))
(check-sat)
(pop)
(exit)

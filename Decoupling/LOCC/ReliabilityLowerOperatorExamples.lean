import Decoupling.LOCC.ReliabilityLowerOperator

open QIT Decoupling.LOCC

example {a b : Type} [DecidableEq a] [DecidableEq b] {P : CMatrix (a × b)} {d : ℕ}
    (h : OperatorTerms P d) : OperatorTerms (1-P) (1+d) := OperatorTerms.one.sub h

#print axioms Decoupling.LOCC.OperatorTerms.sub
#print axioms Decoupling.LOCC.OperatorTerms.mono

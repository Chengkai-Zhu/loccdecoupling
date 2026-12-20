import Decoupling.LOCC.RepairOracleSiteTensor

open QIT Decoupling.LOCC

example {a b : Type} [DecidableEq a] [DecidableEq b] (P : CMatrix (a × b))
    (u u' : TensorPower a 2) (v v' : TensorPower b 2) :
    repairOracleMatrix (n := 2) (by decide) P ((some 1,u),v) ((some 1,u'),v') =
      repairSiteOperator P 1 (u,v) (u',v') :=
  repairOracleMatrix_site _ _ _ _ _ _ _

#print axioms Decoupling.LOCC.repairOracleMatrix_site

import Decoupling.LOCC.RepairOracleWiring
import Decoupling.LOCC.RepairOracleMove
import Decoupling.LOCC.RepairOracleIndex

/-! Send the address to Bob, then collect it with the selected quantum
register. The inverse path can be run even after a joint gate on the port. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] {k t : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]

def oraclePortOrder (I a b x : Type) : ((x × a) × (I × b)) ≃ ((I × a × b) × x) where
  toFun z := ((z.2.1,z.1.2,z.2.2),z.1.1)
  invFun z := ((z.2,z.1.2.1),(z.1.1,z.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A general two-message port, with no restriction on the sizes of
the residual registers x and y. -/
def oracleRoute (A : a ≃ (x × c) × I) (B : b × I ≃ y × (I × d)) :
    a × b ≃ ((I × c × d) × x) × y :=
  ((((A.prodCongr (Equiv.refl b)).trans (repairMoveLeftEquiv (x × c) b I).symm).trans
    ((Equiv.refl (x × c)).prodCongr B)).trans (repairMoveLeftEquiv (x × c) y (I × d))).trans
      ((oraclePortOrder I c d x).prodCongr (Equiv.refl y))

theorem oracleRoute_link
    (A : a ≃ (x × c) × I) (B : b × I ≃ y × (I × d)) :
    OracleLink (ceilLog2 (Fintype.card I) + ceilLog2 (Fintype.card (I × d))) (oracleRoute A B) := by
  have ha : OracleLink (ceilLog2 (Fintype.card I)) (repairMoveLeftEquiv (x × c) b I).symm :=
    ⟨repairMoveRight _ _ _, repairMoveLeft _ _ _⟩
  have hb : OracleLink (ceilLog2 (Fintype.card (I × d))) (repairMoveLeftEquiv (x × c) y (I × d)) :=
    ⟨repairMoveLeft _ _ _, repairMoveRight _ _ _⟩
  simpa only [oracleRoute,Nat.zero_add,Nat.add_zero] using
    ((((OracleLink.relabel A (Equiv.refl b)).trans ha).trans
      (OracleLink.relabel (Equiv.refl (x × c)) B)).trans hb).trans
        (OracleLink.relabel (oraclePortOrder I c d x) (Equiv.refl y))

variable {n : ℕ}

def oracleBobOrder (I y d : Type) : (I × y × d) ≃ (y × I × d) where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def repairOracleRoute (a b : Type) (hn : 0 < n) :
    (Option (Fin n) × TensorPower a n) × TensorPower b n ≃
      ((Option (Fin n) × a × b) × TensorPower a (n-1)) × TensorPower b (n-1) :=
  oracleRoute ((repairOracleIndex a hn).trans (Equiv.prodComm _ _))
    (((Equiv.prodComm _ _).trans (repairOracleIndex b hn)).trans (oracleBobOrder _ _ _))

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem repairOracleRoute_apply (hn : 0 < n) (i : Option (Fin n))
    (u : TensorPower a n) (v : TensorPower b n) :
    repairOracleRoute a b hn ((i,u),v) =
      (((i,(repairOraclePick a (repairOracleSite hn i) u).2,
        (repairOraclePick b (repairOracleSite hn i) v).2),
        (repairOraclePick a (repairOracleSite hn i) u).1),
        (repairOraclePick b (repairOracleSite hn i) v).1) := rfl

theorem repairOracleRoute_link (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (hn : 0 < n) :
    OracleLink (ceilLog2 (n+1) + ceilLog2 ((n+1)*Fintype.card b)) (repairOracleRoute a b hn) := by
  simpa only [repairOracleRoute,Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using
    oracleRoute_link ((repairOracleIndex a hn).trans (Equiv.prodComm _ _))
      (((Equiv.prodComm _ _).trans (repairOracleIndex b hn)).trans (oracleBobOrder _ _ _))

end
end Decoupling.LOCC

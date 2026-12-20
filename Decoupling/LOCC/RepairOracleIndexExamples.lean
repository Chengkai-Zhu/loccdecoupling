import Decoupling.LOCC.RepairOracleIndex

open QIT
namespace Decoupling.LOCC
variable {n : ℕ} {a b : Type}

example (hn : 0 < n) (q : Option (Fin n)) (x : TensorPower a n) (v : a) :
    tensorPowerEquiv n ((repairOracleIndex a hn).symm
      (q, (repairOracleIndex a hn (q, x)).2.1, v)).2 =
        Function.update (tensorPowerEquiv n x) (repairOracleSite hn q) v :=
  repairOraclePick_replace _ x v

example {M : Type*} [CommMonoid M] (i : Fin n) (f : a × b → M)
    (x : TensorPower a n) (y : TensorPower b n) :
    ∏ j, f (tensorPowerEquiv n x j, tensorPowerEquiv n y j) =
      f ((repairOraclePick a i x).2, (repairOraclePick b i y).2) *
        ∏ j : Fin (n-1), f (tensorPowerEquiv (n-1) (repairOraclePick a i x).1 j,
                           tensorPowerEquiv (n-1) (repairOraclePick b i y).1 j) := by
  rw [repairOracleRest_prod _ i]
  simp

#print axioms repairOracleSite_some
#print axioms repairOracleSite_none
#print axioms repairOracleRest_ne
#print axioms repairOracleRest_injective
#print axioms repairOracleRest_exists
#print axioms repairOracleRest_prod
#print axioms repairOraclePick_snd
#print axioms repairOraclePick_fst
#print axioms repairOraclePick_symm_site
#print axioms repairOraclePick_symm_rest
#print axioms repairOraclePick_fst_eq_iff
#print axioms repairOraclePick_replace
#print axioms repairOracleIndex_apply
#print axioms repairOracleIndex_symm_apply

end Decoupling.LOCC

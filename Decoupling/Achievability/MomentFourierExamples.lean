import Decoupling.Achievability.MomentFourier

open Decoupling.Achievability

example {r : ℕ} (n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    shiftMatE r n s D C (expUnitary v 0) = 1 := by
  rw [shiftMatE_expUnitary]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_zpow, one_smul, sum_genProjE]

#print axioms Decoupling.Achievability.Moment.weighted_sum
#print axioms Decoupling.Achievability.shiftMatE_expUnitary

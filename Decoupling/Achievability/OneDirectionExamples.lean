import Decoupling.Achievability.OneDirection

/-! A qubit with least eigenvalue 1/2, four retained sites and four vacancies. -/

open Decoupling.Flagged

namespace Decoupling.Achievability

example :
    (∑ j : Fin 9, if (j:ℝ) ≤ 7/2 then binomialWeight 8 (1/2) j else 0) ≤
      Real.exp (-(1/16)) := by
  convert directionTotalHoeffding (n := 8) (q := 1/2) (p := 1/2) (h := 4)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

example :
    (∑ j : Fin 5, if 9/4 ≤ (j:ℝ) then binomialWeight 4 (1/2) j else 0) ≤
      Real.exp (-(1/64)) := by
  convert directionRetainedHoeffding (n := 8) (s := 4) (q := 1/2) (p := 1/2) (h := 4)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    using 1 <;> norm_num

example : (1 + 2^(2*2-1)) * directionRate (1/2) 4 8 =
    9 * Real.exp (-(1/16384)) := by
  norm_num [directionRate]

#print axioms oneDirection
#print axioms directionTotalHoeffding
#print axioms directionRetainedHoeffding
end Decoupling.Achievability

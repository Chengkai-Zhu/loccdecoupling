import Decoupling.LOCC.RepairOracleBudget
import Decoupling.LOCC.RepairGroverBlock
import Decoupling.LOCC.ConversionRepair

/-!
# A uniform power bound for the cost of one search and replacement

The constant depends only on the local dimensions. The estimate is valid
at every block size B ≥ 2 and can be summed over variable block lengths.
-/

open Filter
open scoped Topology
namespace Decoupling.LOCC
noncomputable section

private theorem addressCost_quarter (b : Type) [Fintype b] (B : ℕ) (hB : 1 ≤ B) :
    (repairOracleBudget b B : ℝ) ≤
      (4 * (4 / Real.log 2 + 1) + 2 * ceilLog2 (Fintype.card b)) * (B : ℝ) ^ (1/4 : ℝ) := by
  let t := (B : ℝ) ^ (1/4 : ℝ)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hB) (by norm_num)
  have hc : (ceilLog2 (B+1) : ℝ) ≤ (4 / Real.log 2 + 1) * t := by
    have hlog : Real.log B ≤ 4*t := by
      have h := Real.log_natCast_le_rpow_div B (show (0 : ℝ) < 1/4 by norm_num)
      unfold t
      linarith
    refine (ceilLog2_succ_le_log B hB).trans ?_
    calc
      _ ≤ 4*t / Real.log 2 + t := add_le_add (div_le_div_of_nonneg_right hlog hl.le) ht
      _ = _ := by ring
  have ha : (repairOracleBudget b B : ℝ) ≤
      4 * ceilLog2 (B+1) + 2 * (ceilLog2 (Fintype.card b) : ℝ) := by
    exact_mod_cast repairOracleBudget_le b B
  rw [add_mul, mul_assoc]
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (le_mul_of_one_le_right (by positivity) ht))

theorem repairOracleTileCost (a b : Type) [Fintype a] [Fintype b] :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      0 ≤ ((RepairGrover.iterations B 1 * repairOracleBudget b B +
        repairTeleportationCost a b : ℕ) : ℝ) / B ∧
      ((RepairGrover.iterations B 1 * repairOracleBudget b B +
        repairTeleportationCost a b : ℕ) : ℝ) / B ≤ C / (B : ℝ) ^ (1/4 : ℝ) := by
  let D : ℝ := 4 * (4 / Real.log 2 + 1) + 2 * ceilLog2 (Fintype.card b)
  let L : ℝ := repairTeleportationCost a b
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 ≤ L := Nat.cast_nonneg _
  refine ⟨2 * D + L, by positivity, fun B hB ↦ ⟨by positivity, ?_⟩⟩
  let t := (B : ℝ) ^ (1/4 : ℝ)
  have h1 : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hpos : 0 < (B : ℝ) := zero_lt_one.trans_le h1
  have ht : 0 < t := by unfold t; positivity
  have hts : t*t = Real.sqrt B := by
    unfold t
    rw [← Real.rpow_add hpos, Real.sqrt_eq_rpow]
    norm_num
  have htB : t ≤ B := Real.rpow_le_self_of_one_le h1 (by norm_num)
  have hiter : (RepairGrover.iterations B 1 : ℝ) ≤ 2 * Real.sqrt B := by
    simp only [RepairGrover.iterations, Nat.cast_one, div_one]
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg B)
    linarith [Real.one_le_sqrt.mpr h1]
  rw [div_le_div_iff₀ hpos ht, Nat.cast_add, Nat.cast_mul, add_mul, add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left htB hL)
  have hcost : (repairOracleBudget b B : ℝ) ≤ D * t := addressCost_quarter b B (by omega)
  calc
    _ ≤ (2 * Real.sqrt B * (D * t)) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul hiter hcost (by positivity) (by positivity)) ht.le
    _ = 2 * D * (Real.sqrt B * (t*t)) := by ring
    _ = _ := by rw [hts, Real.mul_self_sqrt hpos.le]

end
end Decoupling.LOCC

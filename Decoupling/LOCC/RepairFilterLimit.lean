import Decoupling.LOCC.RepairFilterRank
import Decoupling.LOCC.MixedSmallNear
import Decoupling.LOCC.ReliabilityAdditivity

/-!
# Orthogonal-ray lower bounds from a single-block estimate

Choose the reciprocal budget L before the block size B, and only then
choose the perturbation p. The probability of at least one bad site
is at most Bp, which places the grouped mixture within the block estimate.
-/

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Decoupling.LOCC

/-- The finite-block inequality needed for the orthogonal-ray limit. -/
def RepairBlockBound : Prop :=
  ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (L e d : ℕ), 1 ≤ L → Fintype.card a ≤ 2^d →
    ∀ (ρ σ : State (a × b)) (P R : CMatrix (a × b)),
      P.IsHermitian → P * P = P → P * ρ.matrix = ρ.matrix → P * σ.matrix = 0 →
      0 ≤ R → R ≤ 1 → ‖P-R‖ ≤ (1/8:ℝ)^L → OpRankLE R (2^e) →
      ∀ p : unitInterval, (p:ℝ) ≤ (1/4:ℝ)^L →
        (L:ℝ) * (entanglementCost ρ).toReal ≤
          (L:ℝ) * (entanglementCost (convexMix p p.2.1 p.2.2 ρ σ)).toReal +
          (e+4:ℝ)*L + 3*d + (entanglementCost ρ).toReal

private theorem groupedWeight (B L : ℕ) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : unitInterval, 0 < (p:ℝ) ∧ (p:ℝ) < ε ∧
      1 - (1 - (p:ℝ))^B ≤ (1/4:ℝ)^L := by
  obtain ⟨p, hp, hb⟩ := mixedSmallFraction B (show 0 < min ε ((1/4:ℝ)^L) by positivity)
  rw [lt_min_iff] at hb
  refine ⟨p, hp, (le_mul_of_one_le_right hp.le (by exact_mod_cast hB)).trans_lt hb.1, ?_⟩
  have h := one_add_mul_le_pow (show -2 ≤ -(p:ℝ) by linarith [p.2.2]) B
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
  linarith [hb.2]

private theorem cancel_block {L B e D : ℕ} (hL : 0 < L) (hB : L ≤ B) (he : e*L ≤ B)
    {x y ε : ℝ} (hε : 5 + 3*(D:ℝ) + x < (L:ℝ)*ε)
    (h : (L:ℝ) * (B*x) ≤ (L:ℝ) * (B*y) + (e+4:ℝ)*L + 3*((D*B:ℕ):ℝ) + B*x) :
    x ≤ y + ε := by
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hL.trans_le hB
  have hLB : (L:ℝ) ≤ B := by exact_mod_cast hB
  have he' : (e:ℝ)*L ≤ B := by exact_mod_cast he
  have hε' := mul_lt_mul_of_pos_left hε hB0
  rw [Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)*B by positivity)
  linarith

/-- Along each orthogonal direction, a sufficiently small positive mixture
loses at most ε in entanglement cost. -/
theorem cost_orthogonal_of_block (h : RepairBlockBound)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ χ : State (a × b)) (P : CMatrix (a × b)) :
    P.IsHermitian → P * P = P → P * σ.matrix = σ.matrix → P * χ.matrix = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ p : unitInterval, 0 < (p:ℝ) ∧ (p:ℝ) < ε ∧
        (entanglementCost σ).toReal ≤
          (entanglementCost (convexMix p p.2.1 p.2.2 σ χ)).toReal + ε := by
  intro hh hi hs hc ε hε
  let D := ceilLog2 (Fintype.card a)
  obtain ⟨L, hsize⟩ := exists_nat_gt ((5 + 3*(D:ℝ) + (entanglementCost σ).toReal)/ε)
  have hL : 0 < L := by exact_mod_cast lt_trans (a := (0 : ℝ)) (by positivity) hsize
  obtain ⟨B, e, hB, he, hf⟩ := exists_repairFilter_rank a b
    (show 0 < (1/8:ℝ)^L by positivity) L hL
  obtain ⟨R, h0, h1, herr, hr⟩ := hf P hh hi
  have hb : 1 ≤ B := hL.trans_le hB
  obtain ⟨p, hp, hsmall, hweight⟩ := groupedWeight B L hb hε
  obtain ⟨hQ, hQi, hQs, ξ, q, hq, hQξ, hmix⟩ :=
    RepairRankCut.exists_block_mix σ χ P hh hi hs hc p hp B hb
  have hd : Fintype.card (TensorPower a B) ≤ 2^(D*B) := by
    rw [tensorPower_card, pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 _) _
  have hcost := h (TensorPower a B) (TensorPower b B) L e (D*B) hL hd
    (σ.tensorPowerBipartite B) ξ _ R hQ hQi hQs hQξ h0 h1 herr hr q (hq.trans_le hweight)
  rw [← hmix, entanglementCost_tensorPowerBipartite σ B hb,
    entanglementCost_tensorPowerBipartite _ B hb, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hcost
  exact ⟨p, hp, hsmall, cancel_block hL hB he ((div_lt_iff₀ hε).mp hsize) hcost⟩

end Decoupling.LOCC

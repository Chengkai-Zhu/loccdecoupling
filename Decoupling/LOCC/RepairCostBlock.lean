import Decoupling.LOCC.RepairPostselect
import Decoupling.LOCC.RepairRankWord

/-!
# A cost inequality for a mixture on orthogonal supports

First fix the error tolerance in the finite Schmidt-number estimate.
Then take sufficiently many independent blocks. No convergence rate of
the original preparation protocol is required.
-/
open QIT Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

namespace Decoupling.LOCC
noncomputable section

private theorem repairCost_arithmetic {L j e d s : ℕ} {C D : ℝ}
    (hL : 1 ≤ L) (hj : 1 ≤ j) (hs : (s:ℝ) ≤ (D+1)*(↑(L*j):ℝ))
    (h : ((L:ℝ)*j - j)*C ≤ (↑((e+2)*(L*j)+2*d*j):ℝ) + s + 1 +
      (d:ℝ)*(L*j : ℕ)/L) :
    (L:ℝ)*C ≤ (L:ℝ)*D + (e+4:ℝ)*L + 3*d + C := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hl' : (0:ℝ) < L := by linarith
  have hj0 : (0:ℝ) < j := by linarith
  push_cast at h hs
  rw [show (d:ℝ)*(L*j)/L = d*j by field_simp] at h
  apply le_of_mul_le_mul_right _ hj0
  linarith [one_le_mul_of_one_le_of_one_le hl hj']

theorem repairCost_block (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (L e d : ℕ) (hL : 1 ≤ L) (hd : Fintype.card a ≤ 2^d)
    (ρ σ : State (a × b)) (P R : CMatrix (a × b))
    (hP : P.IsHermitian) (hi : P*P=P)
    (hρ : P*ρ.matrix=ρ.matrix) (hσ : P*σ.matrix=0) (hr : 0 ≤ R) (hr1 : R ≤ 1)
    (he : ‖P-R‖ ≤ (1/8:ℝ)^L) (hop : OpRankLE R (2^e))
    (p : unitInterval) (hp : (p:ℝ) ≤ (1/4:ℝ)^L) :
    (L:ℝ) * (entanglementCost ρ).toReal ≤
      (L:ℝ) * (entanglementCost (convexMix p p.2.1 p.2.2 ρ σ)).toReal +
        (e+4:ℝ)*L + 3*d + (entanglementCost ρ).toReal := by
  let μ := convexMix p p.2.1 p.2.2 ρ σ
  let t := ((1/2:ℝ)^(L+1))^2 / 4
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2*t < 1 := by
    have h : ((1/2:ℝ)^(L+1))^2 ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    unfold t
    linarith
  have ha := repairRank_eventually μ (u := (entanglementCost μ).toReal + 1)
    (ε := t^2 / 4) (by linarith) (by positivity)
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.and (hg.eventually (Iio_mem_nhds ht)))
  let j := N+2
  have hj : 2 ≤ j := by unfold j; omega
  have hm := Nat.le_mul_of_pos_left j hL
  obtain ⟨⟨s,hs,τ,hτ,herr⟩,htm⟩ := hN (L*j) (by unfold j at *; omega)
  obtain ⟨x,hx,ξ,hξ,hclose⟩ := RepairSelect.extract (L := L) (j := j) ρ σ P hP hi hρ hσ p hp
    (hj.trans hm) ht ht' (le_of_lt htm) τ hτ herr
    (repairPattern_approx (j := j) hL P R hr hr1 he hop hd)
  have hb := RepairSelect.block_cost hL ρ σ hd x hx ξ hξ
    (hclose.trans (by unfold t; linarith))
  exact repairCost_arithmetic hL (by omega) hs hb

end
end Decoupling.LOCC

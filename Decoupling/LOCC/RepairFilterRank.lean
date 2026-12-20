import Decoupling.LOCC.RepairFilterBudget
import Decoupling.LOCC.RepairRankBlock
import Decoupling.LOCC.RepairRankPolynomial

/-!
# Approximation of an all-pass tensor by a low-rank bipartite operator

For fixed local dimensions, tolerance and reciprocal budget L, the same
block length and exponent work for all local orthogonal projections.
-/

open QIT Matrix Decoupling.Converse
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.LOCC

noncomputable section

namespace RepairRankCut

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {B : ℕ}

private theorem intersection_sites (P : CMatrix (a × b))
    (S : Fin B → CMatrix (TensorPower a B × TensorPower b B))
    (hS : ∀ i, S i = tensor (fun j => if i = j then P else 1))
    (hc : ∀ i j, Commute (S i) (S j)) :
    projectionIntersection S hc = tensor (fun _ => P) := by
  have he (T : Finset (Fin B)) (ht : (T : Set (Fin B)).Pairwise (Function.onFun Commute S)) :
      T.noncommProd S ht = tensor (fun j => if j ∈ T then P else 1) := by
    induction T using Finset.induction_on with
    | empty => simp [tensor_one]
    | @insert i T hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ih, hS, tensor_mul]
      congr 1
      funext j
      by_cases hj : i = j
      · subst j
        simp [hi]
      simp [hj, Ne.symm hj]
  simpa only [projectionIntersection, Finset.mem_univ, ite_true] using
    he Finset.univ (fun i _ j _ _ => hc i j)

private theorem site_projections (P : CMatrix (a × b)) (hh : P.IsHermitian) (hi : P * P = P)
    (S : Fin B → CMatrix (TensorPower a B × TensorPower b B))
    (hS : ∀ i, S i = tensor (fun j => if i = j then P else 1)) :
    (∀ i, (S i).IsHermitian) ∧ (∀ i, S i * S i = S i) ∧ ∀ i j, Commute (S i) (S j) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [hS]
    apply tensor_hermitian
    intro j
    split
    · exact hh
    · exact Matrix.isHermitian_one
  · rw [hS, tensor_mul]
    congr 1
    funext j
    split <;> simp [hi]
  · change S i * S j = S j * S i
    rw [hS, hS, tensor_mul, tensor_mul]
    congr 1
    funext k
    split_ifs <;> simp

end RepairRankCut

open RepairRankCut

/-- Approximate the tensor power of any orthogonal projection using a positive
contraction with at most 2^e product terms, with e/B at most 1/L. -/
theorem exists_repairFilter_rank (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (hL : 0 < L) :
    ∃ B e : ℕ, L ≤ B ∧ e*L ≤ B ∧ ∀ P : CMatrix (a × b),
      P.IsHermitian → P * P = P → ∃ R : CMatrix (TensorPower a B × TensorPower b B),
        0 ≤ R ∧ R ≤ 1 ∧ ‖tensor (fun _ : Fin B => P) - R‖ ≤ δ ∧ OpRankLE R (2^e) := by
  let r := (Fintype.card a)^2
  let k := 1+r
  obtain ⟨K, _, hf⟩ := exists_repairFilter hδ
  obtain ⟨B, j, d, hB, hj, hd, he⟩ := repairFilter_budget K k L
  have hm := hL.trans_le hB
  obtain ⟨p, hdeg, hp⟩ := hf B hm
  have hpd : p.natDegree ≤ d := by exact_mod_cast hdeg.trans hd
  refine ⟨B, d * (1+j+k), hB, he, fun P hh hi => ?_⟩
  let S (i : Fin B) := tensor (fun j => if i = j then P else 1)
  obtain ⟨hs, hid, hc⟩ := site_projections P hh hi S (fun _ => rfl)
  obtain ⟨h0, h1, herr⟩ := hp S hs hid hc
  refine ⟨_, h0, h1, ?_, OpRankLE.aeval_sum_compl_pow S
    (fun i => OpRankLE.tensor_site i P (OpRankLE.card_sq P)) hm p hpd j k hj
    k.lt_two_pow_self.le⟩
  rw [norm_sub_rev, ← intersection_sites P S (fun _ => rfl) hc]
  exact herr

end
end Decoupling.LOCC

import Decoupling.LOCC.ReliabilityAdditivity

/-! # Low-rank truncation of a perturbed tensor power

Expand each purification amplitude as B + E. Truncation retains words with at
most j error factors. No orthogonality between summands is needed. The joint
amplitude error controls the entire output, while rank is bounded separately
on each reference slice.
-/

open QIT Matrix Decoupling.Information

namespace Decoupling.LOCC.RankApprox
noncomputable section

variable {a b c d r u : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [Fintype d] [Fintype r] [DecidableEq r]
  [Fintype u]

def pair (X : r × (a × b) → ℂ) (Y : u × (c × d) → ℂ) :
    (r × u) × ((a × c) × (b × d)) → ℂ :=
  fun i ↦ X (i.1.1, i.2.1.1, i.2.2.1) * Y (i.1.2, i.2.1.2, i.2.2.2)

section
omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [Fintype d]
  [Fintype r] [DecidableEq r] [Fintype u]

private theorem difference_zero (X B : r × (a × b) → ℂ) (Y Z : u × (c × d) → ℂ) :
    pair X Y - pair B Z = pair B (Y-Z) + pair (X-B) Y := by
  funext i
  simp only [pair, Pi.add_apply, Pi.sub_apply]
  ring

private theorem difference_succ (X B : r × (a × b) → ℂ) (Y Z W : u × (c × d) → ℂ) :
    pair X Y - (pair B Z + pair (X-B) W) = pair B (Y-Z) + pair (X-B) (Y-W) := by
  funext i
  simp only [pair, Pi.add_apply, Pi.sub_apply]
  ring

end

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] in
theorem pair_norm (X : r × (a × b) → ℂ) (Y : u × (c × d) → ℂ) :
    ampNorm (pair X Y) = ampNorm X * ampNorm Y := by
  rw [ampNorm, ampNorm, ampNorm, ← Real.sqrt_mul (ampNormSq_nonneg X)]
  congr 1
  let e : (r × u) × ((a × c) × (b × d)) ≃ (r × a × b) × (u × c × d) :=
    { toFun := fun i ↦ ((i.1.1,i.2.1.1,i.2.2.1), (i.1.2,i.2.1.2,i.2.2.2))
      invFun := fun i ↦ ((i.1.1,i.2.1), (i.1.2.1,i.2.2.1), (i.1.2.2,i.2.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  unfold ampNormSq
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro i
  exact map_mul Complex.normSq _ _

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [Fintype d]
  [DecidableEq r] in
private theorem pair_partial (X : r × (a × b) → ℂ) (Y : u × (c × d) → ℂ)
    :
    partialTraceA (rankOneMatrix (pair X Y)) =
      localPair (partialTraceA (rankOneMatrix X)) (partialTraceA (rankOneMatrix Y)) := by
  ext i j
  change (∑ k : r × u, pair X Y (k,i) * star (pair X Y (k,j))) =
    (∑ l, X (l,i.1.1,i.2.1) * star (X (l,j.1.1,j.2.1))) *
    (∑ m, Y (m,i.1.2,i.2.2) * star (Y (m,j.1.2,j.2.2)))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [pair, star_mul]
  ring

theorem rank_add (X Y : a × b → ℂ) :
    schmidtRank (X + Y) ≤ schmidtRank X + schmidtRank Y := by
  have h : (schmidtCoeff (X + Y)).toEuclideanLin =
      (schmidtCoeff X).toEuclideanLin + (schmidtCoeff Y).toEuclideanLin := by
    rw [show schmidtCoeff (X + Y) = schmidtCoeff X + schmidtCoeff Y from rfl]
    exact map_add (Matrix.toLpLin 2 2) _ _
  unfold schmidtRank
  rw [h]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

abbrev Amp (r a b : Type) (n : ℕ) :=
  TensorPower r n × (TensorPower a n × TensorPower b n) → ℂ

def power (X : r × (a × b) → ℂ) : (n : ℕ) → Amp r a b n
  | 0 => fun _ ↦ 1
  | n+1 => pair X (power X n)

def cut (B E : r × (a × b) → ℂ) : (n : ℕ) → ℕ → Amp r a b n
  | 0, _ => fun _ ↦ 1
  | n+1, 0 => pair B (cut B E n 0)
  | n+1, j+1 => pair B (cut B E n (j+1)) + pair E (cut B E n j)

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] in
theorem power_norm (X : r × (a × b) → ℂ) (h : ampNorm X = 1) (n : ℕ) :
    ampNorm (power X n) = 1 := by
  induction n with
  | zero =>
    change ampNorm (fun _ : PUnit × PUnit × PUnit ↦ (1 : ℂ)) = 1
    simp [ampNorm, ampNormSq]
  | succ n ih => exact (pair_norm X (power X n)).trans (by rw [h, ih, one_mul])

omit [DecidableEq r] in
theorem power_partial (ρ : State (a × b)) (X : r × (a × b) → ℂ)
    (h : partialTraceA (rankOneMatrix X) = ρ.matrix) (n : ℕ) :
    partialTraceA (rankOneMatrix (power X n)) = (ρ.tensorPowerBipartite n).matrix := by
  induction n with
  | zero =>
    ext i j
    change (∑ _ : PUnit, (1 : ℂ) * star (1 : ℂ)) = 1
    simp
  | succ n ih =>
    refine (pair_partial X (power X n)).trans ?_
    rw [h, ih]
    ext i j
    rfl

omit [Fintype r] [DecidableEq r] in
theorem cut_rank (B E : r × (a × b) → ℂ) {s d : ℕ}
    (hB : ∀ i, schmidtRank (fun x ↦ B (i,x)) ≤ 2 ^ s) (hd : Fintype.card a ≤ 2 ^ d)
    (n j : ℕ) (i : TensorPower r n) :
    schmidtRank (fun x ↦ cut B E n j (i,x)) ≤ 2 ^ ((s+1)*n + d*j) := by
  induction n generalizing j with
  | zero =>
    refine (schmidtRank_le_card_left _).trans ?_
    rw [tensorPower_card, pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    let p := fun j ↦ (s+1)*n + d*j
    have left (l : ℕ) : schmidtRank (fun x ↦ pair B (cut B E n l) (i,x)) ≤ 2 ^ (s + p l) := by
      rw [pow_add]
      exact (schmidtRank_tensorAmplitude_le (fun x ↦ B (i.1,x))
        (fun x ↦ cut B E n l (i.2,x))).trans (Nat.mul_le_mul (hB _) (ih _ _))
    cases j with
    | zero =>
      refine (left 0).trans (Nat.pow_le_pow_right (by decide) ?_)
      dsimp [p]
      rw [Nat.mul_succ]
      omega
    | succ j =>
      have right : schmidtRank (fun x ↦ pair E (cut B E n j) (i,x)) ≤ 2 ^ (d + p j) := by
        rw [pow_add]
        exact (schmidtRank_tensorAmplitude_le (fun x ↦ E (i.1,x))
          (fun x ↦ cut B E n j (i.2,x))).trans
          (Nat.mul_le_mul ((schmidtRank_le_card_left _).trans hd) (ih _ _))
      have h := (rank_add (fun x ↦ pair B (cut B E n (j+1)) (i,x))
        (fun x ↦ pair E (cut B E n j) (i,x))).trans (Nat.add_le_add (left (j+1)) right)
      refine h.trans ?_
      have he : (s+1)*(n+1) + d*(j+1) = (s + p (j+1)) + 1 := by
        dsimp [p]
        ring
      rw [he, pow_succ, Nat.mul_two]
      apply Nat.add_le_add_left
      apply Nat.pow_le_pow_right (by decide)
      dsimp [p]
      rw [Nat.mul_succ d]
      omega

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] in
theorem cut_error (X B : r × (a × b) → ℂ) {δ : ℝ}
    (hX : ampNorm X = 1) (hB : ampNorm B ≤ 1) (hE : ampNorm (X - B) ≤ δ)
    (n j : ℕ) :
    ampNorm (power X n - cut B (X-B) n j) ≤ 2 ^ n * δ ^ (j+1) := by
  have hd : 0 ≤ δ := (ampNorm_nonneg _).trans hE
  induction n generalizing j with
  | zero =>
    rw [power, cut, sub_self]
    simp only [ampNorm, ampNormSq, Pi.zero_apply, map_zero, Finset.sum_const_zero,
      Real.sqrt_zero]
    positivity
  | succ n ih =>
    let E := X - B
    let R := fun l ↦ power X n - cut B E n l
    have hR (l : ℕ) : ampNorm (pair B (R l)) ≤ 2 ^ n * δ ^ (l+1) := by
      rw [pair_norm]
      exact (mul_le_of_le_one_left (ampNorm_nonneg _) hB).trans (ih l)
    rw [pow_succ', mul_assoc, two_mul]
    cases j with
    | zero =>
      have he : power X (n+1) - cut B (X-B) (n+1) 0 =
          pair B (R 0) + pair E (power X n) := difference_zero X B (power X n) (cut B E n 0)
      rw [he]
      refine (ampNorm_add_le _ _).trans (add_le_add (hR 0) ?_)
      refine (pair_norm E (power X n)).le.trans ?_
      rw [power_norm X hX, mul_one, pow_one]
      exact hE.trans (le_mul_of_one_le_left hd (one_le_pow₀ (by norm_num)))
    | succ j =>
      have he : power X (n+1) - cut B (X-B) (n+1) (j+1) =
          pair B (R (j+1)) + pair E (R j) :=
        difference_succ X B (power X n) (cut B E n (j+1)) (cut B E n j)
      rw [he]
      refine (ampNorm_add_le _ _).trans (add_le_add (hR _) ?_)
      refine (pair_norm E (R j)).le.trans ?_
      refine (mul_le_mul hE (ih j) (ampNorm_nonneg _) hd).trans_eq ?_
      ring

end
end Decoupling.LOCC.RankApprox

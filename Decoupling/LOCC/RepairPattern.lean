import Decoupling.LOCC.RepairRankCut
import Decoupling.LOCC.ReliabilityRouting

/-! # Exact pattern measurement for two orthogonal components

The projection P detects the first state and its complement the second.
The measurement has a separate branch for every binary word, including
those of weight zero at the endpoints of the mixing interval.
-/

open QIT Matrix
open scoped ComplexOrder
namespace Decoupling.LOCC
noncomputable section
open RepairRankCut
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ}

private def patternCoords (a b : Type) (n : ℕ) :
    TensorPower a n × TensorPower b n ≃ (Fin n → a × b) :=
  ((tensorPowerEquiv n).prodCongr (tensorPowerEquiv n)).trans
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ a) (fun _ ↦ b)).symm

omit [DecidableEq a] [DecidableEq b] in
theorem pattern_tensor_mul (A B : Fin n → CMatrix (a × b)) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext u v
  let e := patternCoords a b n
  let f (i : Fin n) (w : a × b) := A i (e u i) w * B i w (e v i)
  rw [Matrix.mul_apply]
  trans ∏ i, ∑ w, f i w
  · rw [Fintype.prod_sum]
    apply Fintype.sum_equiv e
    intro w
    unfold tensor
    rw [← Finset.prod_mul_distrib]
    rfl
  · rfl

theorem pattern_tensor_one (a b : Type) [DecidableEq a] [DecidableEq b] (n : ℕ) :
    tensor (fun _ : Fin n ↦ (1 : CMatrix (a × b))) = 1 := by
  ext u v
  let e := patternCoords a b n
  rw [Matrix.one_apply]
  by_cases huv : u = v
  · subst v
    simp [tensor]
  · rw [ite_eq_right huv]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (e.injective.ne huv)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- The product of the site projectors, with one denoting the complement of P. -/
def repairPattern (P : CMatrix (a × b)) {n : ℕ} (x : Fin n → Fin 2) :
    CMatrix (TensorPower a n × TensorPower b n) :=
  tensor (fun i ↦ if x i = 1 then 1-P else P)

omit [Fintype a] [Fintype b] in
theorem repairPattern_star (P : CMatrix (a × b)) (hp : P.IsHermitian) (x : Fin n → Fin 2) :
    star (repairPattern P x) = repairPattern P x := by
  ext u v
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  unfold repairPattern tensor
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  split
  · exact (Matrix.isHermitian_one.sub hp).apply _ _
  · exact hp.apply _ _

theorem repairPattern_idempotent (P : CMatrix (a × b)) (hi : P*P=P) (x : Fin n → Fin 2) :
    repairPattern P x * repairPattern P x = repairPattern P x := by
  unfold repairPattern
  rw [pattern_tensor_mul]
  congr 1
  funext i
  split
  · rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
  · exact hi

theorem repairPattern_complete (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P*P=P)
    (n : ℕ) :
    ∑ x : Fin n → Fin 2, star (repairPattern P x) * repairPattern P x = 1 := by
  simp_rw [repairPattern_star P hp, repairPattern_idempotent P hi]
  rw [← pattern_tensor_one a b n]
  ext u v
  let e := patternCoords a b n
  let f (i : Fin n) (s : Fin 2) := (if s = 1 then 1-P else P) (e u i) (e v i)
  rw [Matrix.sum_apply]
  trans ∏ i, ∑ s, f i s
  · rw [Fintype.prod_sum]
    rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change _ = (1 : CMatrix (a × b)) (e u i) (e v i)
    simp [f, Fin.sum_univ_two]

private theorem pattern_string (ρ σ : State (a × b)) (x : Fin n → Fin 2) :
    (reliabilityString ρ σ n x).matrix =
      tensor (fun i ↦ (if x i = 1 then σ else ρ).matrix) := by
  induction n with
  | zero =>
    ext u v
    rw [reliabilityString, tensor, Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ n ih =>
    rw [reliabilityString, tensor_succ]
    dsimp only
    rw [← ih (fun i ↦ x i.succ)]
    rfl

/-- A word survives exactly its own pattern, with the state unchanged. -/
theorem repairPattern_string (ρ σ : State (a × b)) (P : CMatrix (a × b))
    (hρ : P*ρ.matrix=ρ.matrix) (hσ : P*σ.matrix=0) (x y : Fin n → Fin 2) :
    repairPattern P x * (reliabilityString ρ σ n y).matrix =
      if y = x then (reliabilityString ρ σ n y).matrix else 0 := by
  rw [pattern_string, repairPattern, pattern_tensor_mul]
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    congr 1
    funext i
    split
    · rw [sub_mul, one_mul, hσ, sub_zero]
    · exact hρ
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hz : (if x i = 1 then 1-P else P) * (if y i = 1 then σ else ρ).matrix = 0 := by
      by_cases hx : x i = 1
      · rw [ite_eq_left hx, ite_eq_right (show y i ≠ 1 by omega), sub_mul, one_mul, hρ, sub_self]
      · rw [ite_eq_right hx, ite_eq_left (show y i = 1 by omega), hσ]
    ext u v
    unfold tensor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    dsimp only
    rw [hz]
    rfl

theorem repairPattern_branch (ρ σ : State (a × b)) (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hρ : P*ρ.matrix=ρ.matrix) (hσ : P*σ.matrix=0) (p : unitInterval) {n : ℕ}
    (x : Fin n → Fin 2) :
    repairPattern P x * ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n).matrix *
      star (repairPattern P x) =
        (flaggedWeight p x : ℂ) • (reliabilityString ρ σ n x).matrix := by
  have he : (reliabilityString ρ σ n x).matrix * star (repairPattern P x) =
      (reliabilityString ρ σ n x).matrix := by
    have hh := congrArg star (repairPattern_string ρ σ P hρ hσ x x)
    rw [ite_eq_left rfl, star_mul,
      show star (reliabilityString ρ σ n x).matrix = (reliabilityString ρ σ n x).matrix from
        (reliabilityString ρ σ n x).pos.isHermitian.eq] at hh
    rw [repairPattern_star P hp] at hh ⊢
    exact hh
  rw [reliabilityString_average, Matrix.mul_sum]
  simp only [Matrix.mul_smul, repairPattern_string ρ σ P hρ hσ, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_mul, he]

end
end Decoupling.LOCC

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial extension from the coordinate lines

A rational function on a principal open set is polynomial if its restriction
to every coordinate line meeting that set is polynomial. The proof uses
finite interpolation. At each stage only finitely many specializations of
the denominator need to remain nonzero polynomials.
-/

open MvPolynomial

namespace Decoupling.Representation

noncomputable section

variable {σ : Type} [DecidableEq σ]

omit [DecidableEq σ] in
/-- Equality on a nonempty principal open set determines the polynomial. -/
theorem polynomial_eq_of_nonzero (P Q D : MvPolynomial σ ℂ) (hd : D ≠ 0)
    (he : ∀ x, eval x D ≠ 0 → eval x P = eval x Q) : P = Q := by
  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro x
  by_cases h : eval x D = 0
  · simp [h]
  rw [map_mul, map_mul, he x h]

/-- A coordinate line, parameterized by the new value of the coordinate. -/
def coordinateLine (x : σ → ℂ) (i : σ) (P : MvPolynomial σ ℂ) : Polynomial ℂ :=
  aeval (Function.update (fun j ↦ Polynomial.C (x j)) i Polynomial.X) P

theorem coordinateLine_eval (x : σ → ℂ) (i : σ) (P : MvPolynomial σ ℂ) (t : ℂ) :
    (coordinateLine x i P).eval t = eval (Function.update x i t) P := by
  let f := Function.update (fun j ↦ Polynomial.C (x j)) i Polynomial.X
  have hf : (fun j ↦ Polynomial.aeval t (f j)) = Function.update x i t := by
    funext j
    by_cases h : j = i <;> simp [f,h]
  change Polynomial.aeval t (aeval f P) = _
  rw [MvPolynomial.comp_aeval_apply, hf]
  rfl

private theorem coordinate_bound (P : MvPolynomial σ ℂ) :
    ∃ d : ℕ, ∀ x i, (coordinateLine x i P).natDegree ≤ d := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun x i ↦ by simp [coordinateLine]⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e, fun x i ↦ ?_⟩
    unfold coordinateLine
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hd x i) (he x i))
  | mul_X p j hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1, fun x i ↦ ?_⟩
    unfold coordinateLine
    rw [map_mul, aeval_X]
    apply Polynomial.natDegree_mul_le.trans
    refine Nat.add_le_add (hd x i) ?_
    by_cases h : j = i <;> simp [h]

private theorem nodes (D : MvPolynomial σ ℂ) (x : σ → ℂ) (i : σ) (hx : eval x D ≠ 0)
    (d : ℕ) : ∃ s : Finset ℂ, s.card = d+1 ∧ ∀ t ∈ s, eval (Function.update x i t) D ≠ 0 := by
  have hi : {t : ℂ | eval (Function.update x i t) D ≠ 0}.Infinite := by
    intro hf
    have hq : coordinateLine x i D = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine hf.infinite_compl.mono fun z hz ↦ ?_
      simpa [coordinateLine_eval] using hz
    apply hx
    simpa [hq] using (coordinateLine_eval x i D (x i)).symm
  obtain ⟨s,hs,hc⟩ := hi.exists_subset_card_eq (d+1)
  exact ⟨s,hc,fun _ ht ↦ hs ht⟩

omit [DecidableEq σ] in
private theorem substitute_eval (u : σ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (P : MvPolynomial σ ℂ) : eval x (aeval u P) = eval (fun i ↦ eval x (u i)) P :=
  MvPolynomial.comp_aeval_apply u (aeval x) P

private theorem update_eval (u : σ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (i : σ) (t : ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval (Function.update u i (C t)) P) =
      eval (Function.update (fun j ↦ eval x (u j)) i t) P := by
  rw [substitute_eval]
  congr 2
  funext j
  by_cases h : j = i <;> simp [h]

omit [DecidableEq σ] in
private theorem lagrange_eval (s : Finset ℂ) (u : MvPolynomial σ ℂ)
    (Q : ℂ → MvPolynomial σ ℂ) (x : σ → ℂ) :
    eval x (∑ t ∈ s, Q t * Polynomial.aeval u (Lagrange.basis s id t)) =
    (Lagrange.interpolate s id (fun t ↦ eval x (Q t))).eval (eval x u) := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, map_sum, map_mul]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (_ * ·) ?_
  exact (Polynomial.aeval_algHom_apply (aeval x) u _).symm

private theorem interpolate_ratio (P D : MvPolynomial σ ℂ) (x : σ → ℂ) (i : σ)
    (h : coordinateLine x i D ∣ coordinateLine x i P)
    (hx : eval x D ≠ 0) (s : Finset ℂ) (hcard : (coordinateLine x i P).natDegree < s.card)
    (R : ℂ → ℂ) (hn : ∀ t ∈ s, eval (Function.update x i t) D ≠ 0)
    (he : ∀ t ∈ s, eval (Function.update x i t) P = eval (Function.update x i t) D * R t) :
    eval x P = eval x D * (Lagrange.interpolate s id R).eval (x i) := by
  obtain ⟨q,hq⟩ := h
  have hp : coordinateLine x i D ≠ 0 := by
    intro hz
    apply hx
    simpa [hz] using (coordinateLine_eval x i D (x i)).symm
  have hq' (t : ℂ) : eval (Function.update x i t) P =
      eval (Function.update x i t) D * q.eval t := by
    rw [← coordinateLine_eval, ← coordinateLine_eval, hq, Polynomial.eval_mul]
  have hb : q.natDegree ≤ (coordinateLine x i P).natDegree := by
    by_cases hz : q = 0
    · simp [hz]
    rw [hq, Polynomial.natDegree_mul hp hz]
    exact Nat.le_add_left _ _
  have hdeg : q.degree < s.card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hb.trans_lt hcard))
  have hi : q = Lagrange.interpolate s id R :=
    Lagrange.eq_interpolate_of_eval_eq R Function.injective_id.injOn hdeg fun t ht ↦
      mul_left_cancel₀ (hn t ht) ((hq' t).symm.trans (he t ht))
  rw [← hi]
  simpa using hq' (x i)

private theorem substitute_dvd (P D : MvPolynomial σ ℂ)
    (hl : ∀ x, eval x D ≠ 0 → ∀ i, coordinateLine x i D ∣ coordinateLine x i P)
    (S : Finset σ) (u : σ → MvPolynomial σ ℂ)
    (hu : ∀ j ∉ S, ∃ z, u j = C z) (hd : aeval u D ≠ 0) :
    aeval u D ∣ aeval u P := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    choose z hz using (fun j ↦ hu j (Finset.notMem_empty _))
    have eq (p : MvPolynomial σ ℂ) : aeval u p = C (eval z p) := by
      apply MvPolynomial.funext
      intro x
      simp only [substitute_eval, hz, eval_C]
    have hn : eval z D ≠ 0 := fun h ↦ hd (by rw [eq, h, map_zero])
    refine ⟨C (eval z P / eval z D), ?_⟩
    rw [eq, eq D, ← map_mul, mul_div_cancel₀ _ hn]
  | @insert i S hi ih =>
    obtain ⟨x,hx⟩ : ∃ x, eval x (aeval u D) ≠ 0 := by
      by_contra! h
      exact hd (MvPolynomial.funext fun x ↦ by simp [h])
    rw [substitute_eval] at hx
    obtain ⟨d,hbound⟩ := coordinate_bound P
    obtain ⟨s,hc,hn⟩ := nodes D _ i hx d
    let v (t : ℂ) := Function.update u i (C t)
    have hv (t : ℂ) (ht : t ∈ s) : aeval (v t) D ≠ 0 := by
      intro h
      apply hn t ht
      unfold v at h
      rw [← update_eval, h, map_zero]
    have hr (t : ℂ) (ht : t ∈ s) : ∃ q, aeval (v t) P = aeval (v t) D * q := by
      apply ih (v t) _ (hv t ht)
      intro j hj
      by_cases hij : j = i
      · exact ⟨t, by simp [v,hij]⟩
      simpa [v,hij] using hu j (by simp [hij,hj])
    choose! Q hQ using hr
    refine ⟨∑ t ∈ s, Q t * Polynomial.aeval (u i) (Lagrange.basis s id t), ?_⟩
    let H := aeval u D * ∏ t ∈ s, aeval (v t) D
    have hH : H ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr hv)
    apply polynomial_eq_of_nonzero _ _ H hH
    intro y hy
    unfold H at hy
    rw [map_mul, map_prod] at hy
    obtain ⟨hy₀,hy₁⟩ := mul_ne_zero_iff.mp hy
    rw [substitute_eval] at hy₀
    rw [map_mul, substitute_eval, substitute_eval, lagrange_eval]
    refine interpolate_ratio P D _ i (hl _ hy₀ i) hy₀ s
      ((hbound _ _).trans_lt (by rw [hc]; exact Nat.lt_succ_self _)) _ ?_ ?_
    · intro t ht
      rw [← update_eval]
      exact Finset.prod_ne_zero_iff.mp hy₁ t ht
    intro t ht
    rw [← update_eval, ← update_eval, hQ t ht, map_mul]

/-- Coordinatewise divisibility on lines meeting the nonzero locus suffices
for global polynomial divisibility. -/
theorem dvd_of_coordinateLine_dvd [Fintype σ] (P D : MvPolynomial σ ℂ) (hd : D ≠ 0)
    (hl : ∀ x, eval x D ≠ 0 → ∀ i, coordinateLine x i D ∣ coordinateLine x i P) : D ∣ P := by
  simpa only [aeval_X_left_apply] using
    substitute_dvd P D hl Finset.univ X (by simp) (by simpa only [aeval_X_left_apply] using hd)

end
end Decoupling.Representation

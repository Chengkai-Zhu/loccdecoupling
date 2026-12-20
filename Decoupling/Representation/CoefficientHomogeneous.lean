import Decoupling.Achievability.PolynomialModel
import Decoupling.Representation.RegularDensity
import Mathlib.Algebra.Polynomial.Roots

/-!
# Selecting a tensor degree by scalar phases

Each monomial in the matrix entries is a coefficient of a tensor power.
At a fixed unitary, varying the scalar phase identifies the desired degree
by a univariate polynomial identity, even if the given polynomial mixes degrees.
-/

open Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r h : ℕ}

private theorem monomial_as_word (d : (Fin r × Fin r) →₀ ℕ) :
    ∃ (k : ℕ) (a b : Word r k), ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      (d.prod fun ij n ↦ U.1 ij.1 ij.2 ^ n) = diagUnitaryMatrix r k U a b := by
  let T := Σ ij, Fin (d ij)
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, fun U ↦ ?_⟩
  rw [diagUnitaryMatrix_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  symm
  refine (Fintype.prod_equiv e _ (fun x : T ↦ U.1 x.1.1 x.1.2) (fun i ↦ rfl)).trans ?_
  rw [Fintype.prod_sigma]
  simp

private theorem scale_entry (k : ℕ) (a b : Word r k) (U V : Matrix.unitaryGroup (Fin r) ℂ)
    (z : ℂ) (hv : V.1 = z • U.1) :
    diagUnitaryMatrix r k V a b = z ^ k * diagUnitaryMatrix r k U a b := by
  simp only [diagUnitaryMatrix_apply, hv, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A polynomial function transforming with phase weight `h` is in the span of
coefficients of the tensor power of degree `h`. -/
theorem coefficient_mem_of_scaling (f : Matrix.unitaryGroup (Fin r) ℂ → ℂ)
    (p : MvPolynomial (Fin r × Fin r) ℂ)
    (hp : ∀ U, MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p = f U)
    (hs : ∀ U V : Matrix.unitaryGroup (Fin r) ℂ, ∀ z : ℂ, ‖z‖ = 1 →
      V.1 = z • U.1 → f V = z ^ h * f U) :
    f ∈ Submodule.span ℂ (Set.range fun ab : Word r h × Word r h ↦
      fun U ↦ diagUnitaryMatrix r h U ab.1 ab.2) := by
  choose k a b hk using monomial_as_word (r := r)
  let t (d : (Fin r × Fin r) →₀ ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :=
    p.coeff d * diagUnitaryMatrix r (k d) U (a d) (b d)
  have hexp (V : Matrix.unitaryGroup (Fin r) ℂ) : f V = ∑ d ∈ p.support, t d V := by
    rw [← hp]
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, hk, t]
  have hpoly (U : Matrix.unitaryGroup (Fin r) ℂ) :
      Polynomial.monomial h (f U) =
        ∑ d ∈ p.support, Polynomial.monomial (k d) (t d U) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite_unit_phases.mono ?_
    intro z hz
    let V := phaseUnitary z hz * U
    have hv : V.1 = z • U.1 := by
      change (z • (1 : Mat r)) * U.1 = _
      rw [Matrix.smul_mul, Matrix.one_mul]
    change Polynomial.eval z _ = Polynomial.eval z _
    rw [Polynomial.eval_monomial, mul_comm, ← hs U V z hz hv, hexp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Polynomial.eval_monomial]
    unfold t
    rw [scale_entry _ _ _ U V z hv]
    ring
  have he : f = ∑ d ∈ p.support, if k d = h then t d else 0 := by
    funext U
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff h) (hpoly U)
    simpa only [Polynomial.coeff_monomial_same, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_apply, ite_apply, Pi.zero_apply, ite_true] using hc
  rw [he]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  split
  · next hd =>
      subst h
      exact Submodule.smul_mem _ (p.coeff d) (Submodule.subset_span ⟨(a d, b d), rfl⟩)
  · exact Submodule.zero_mem _

end

end Decoupling.Representation

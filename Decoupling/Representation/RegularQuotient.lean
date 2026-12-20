import Decoupling.Representation.RegularDensity
import Decoupling.Representation.RegularPerturbation

/-!
# Removing determinant denominators from nonnegative frequencies

A matrix polynomial restricted to each translated single-site phase
circle has the factor z^s whenever the associated determinant-twisted
coefficient has no negative frequencies. The scalar identities extend
to arbitrary left and right matrices by polynomial density. Coordinate
interpolation then removes the determinant denominator globally.
-/

open Matrix MvPolynomial

namespace Decoupling.Representation
noncomputable section

variable {r s : ℕ}
private abbrev Index (r : ℕ) := Fin r × Fin r
private abbrev Poly (r : ℕ) := MvPolynomial (Index r) ℂ
private abbrev Square (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R

private def scaling (P : Poly r) (U V : Square r (Poly r)) (i : Fin r) : Polynomial (Poly r) :=
  eval₂Hom (Polynomial.C.comp C) (fun ij ↦
    Polynomial.C ((U * V) ij.1 ij.2) + (Polynomial.X - 1) *
      Polynomial.C ((U * Matrix.single i i (1 : Poly r) * V) ij.1 ij.2)) P

private theorem scaling_eval (P : Poly r) (U V : Square r (Poly r)) (i : Fin r)
    (x : Index r → ℂ) (z : ℂ) :
    ((scaling P U V i).map (eval x)).eval z =
      eval (fun ij ↦ (U.map (eval x) * (1 + (z-1) • Matrix.single i i (1 : ℂ)) *
        V.map (eval x)) ij.1 ij.2) P := by
  let f : Polynomial (Poly r) →+* ℂ :=
    (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (eval x))
  change f (scaling P U V i) = _
  have hf : f.comp (Polynomial.C.comp C) = RingHom.id ℂ := by
    ext a
    simp [f]
  rw [scaling, map_eval₂Hom, hf]
  refine congrArg (fun y ↦ eval y P) ?_
  funext ij
  rw [map_add, map_mul, map_sub, map_one]
  simp only [f, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
    Polynomial.map_C, Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.map_apply (M := U * V) (f := eval x),
    ← Matrix.map_apply (f := eval x) (M := U * Matrix.single i i (1 : Poly r) * V)]
  simp only [Matrix.map_mul, Matrix.map_single, map_one]

private def hasFactor (P : Poly r) (s : ℕ) (U V : Square r ℂ) (i : Fin r) : Prop :=
  ∃ q : Polynomial ℂ, ∀ z : ℂ,
    eval (fun ij ↦ (U * (1 + (z-1) • Matrix.single i i (1 : ℂ)) * V) ij.1 ij.2) P =
      z^s * q.eval z

private theorem extend_scaling (P : Poly r) (s : ℕ) (U V : Square r (Poly r)) (i : Fin r)
    (h : ∀ W : Matrix.unitaryGroup (Fin r) ℂ, ∃ q : Polynomial ℂ, ∀ z : ℂ, ‖z‖ = 1 →
      let x := fun ij : Index r ↦ W.1 ij.1 ij.2
      eval (fun ij ↦ (U.map (eval x) * (1 + (z-1) • Matrix.single i i (1 : ℂ)) *
        V.map (eval x)) ij.1 ij.2) P = z^s * q.eval z)
    (x : Index r → ℂ) : hasFactor P s (U.map (eval x)) (V.map (eval x)) i := by
  have hd : Polynomial.X ^ s ∣ scaling P U V i := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    apply polynomial_zero_of_unitary
    intro W
    obtain ⟨q,hq⟩ := h W
    let y : Index r → ℂ := fun ij ↦ W.1 ij.1 ij.2
    have hW : (scaling P U V i).map (eval y) = Polynomial.X ^ s * q := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine infinite_unit_phases.mono fun z hz ↦ ?_
      rw [Set.mem_ofPred_eq, scaling_eval, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
      exact hq z hz
    have hh := Polynomial.X_pow_dvd_iff.mp (show Polynomial.X ^ s ∣
      (scaling P U V i).map (eval y) from ⟨q,hW⟩) k hk
    rw [Polynomial.coeff_map] at hh
    exact hh
  obtain ⟨q,hq⟩ := hd
  refine ⟨q.map (eval x), fun z ↦ ?_⟩
  rw [← scaling_eval, hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

private def varMatrix (r : ℕ) : Square r (Poly r) := Matrix.of fun i j ↦ X (i,j)

private theorem varMatrix_map (A : Square r ℂ) :
    (varMatrix r).map (eval (fun ij ↦ A ij.1 ij.2)) = A := by
  ext i j
  simp [varMatrix]

private theorem constMatrix_map (A : Square r ℂ) (x : Index r → ℂ) :
    (A.map (C : ℂ →+* Poly r)).map (eval x) = A := by
  ext i j
  simp

/-- It suffices to test two-sided unitary translates on the unit circle.
The quotient returned here is polynomial on the full ambient matrix space. -/
theorem exists_regular_quotient (s : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ)
    (h : ∀ (U V : Matrix.unitaryGroup (Fin r) ℂ) (i : Fin r), ∃ q : Polynomial ℂ,
      ∀ z : ℂ, ‖z‖ = 1 →
      eval (fun ij ↦ (U.1 * (1 + (z-1) • Matrix.single i i (1 : ℂ)) * V.1) ij.1 ij.2) P =
        z^s * q.eval z) :
    ∃ Q : MvPolynomial (Fin r × Fin r) ℂ, ∀ A : Matrix (Fin r) (Fin r) ℂ,
      eval (fun ij ↦ A ij.1 ij.2) P = A.det^s * eval (fun ij ↦ A ij.1 ij.2) Q := by
  apply exists_regular_quotient_of_scalings
  intro A B i
  have hv (V : Matrix.unitaryGroup (Fin r) ℂ) : hasFactor P s A V.1 i := by
    have he := extend_scaling P s (varMatrix r) (V.1.map C) i (by
      intro W
      obtain ⟨q,hq⟩ := h W V i
      refine ⟨q,fun z hz ↦ ?_⟩
      dsimp only
      rw [varMatrix_map, constMatrix_map]
      exact hq z hz) (fun ij ↦ A ij.1 ij.2)
    rwa [varMatrix_map, constMatrix_map] at he
  have he := extend_scaling P s (A.map C) (varMatrix r) i (by
    intro W
    obtain ⟨q,hq⟩ := hv W
    refine ⟨q,fun z _ ↦ ?_⟩
    dsimp only
    rw [varMatrix_map, constMatrix_map]
    exact hq z) (fun ij ↦ B ij.1 ij.2)
  rw [varMatrix_map, constMatrix_map] at he
  exact he

end
end Decoupling.Representation

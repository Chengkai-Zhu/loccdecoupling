import Decoupling.Achievability.Generator

/-!
# Regression checks for `Decoupling/Achievability/Generator.lean`

This file records the elaborated types of the T5 deliverables of the A3–A5
design (revision 5, with the reconciled rectangular-transport corrections) and
prints the axiom dependencies of the exported theorems.  It imports only
`Decoupling.Achievability.Generator` and contains no proofs beyond definitional
type checks.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

noncomputable section

section RegressionChecks

variable {r n s : ℕ} (D : Mat r) (C : PolarControl r) (P : Mat r)
  (v : UnitVec r) (t u : ℝ) (i j k : ℕ) (m : ℤ) (A : MatSphere r)

example (x : EuclideanSpace ℂ (Fin r)) : (projMat x).IsHermitian :=
  projMat_isHermitian x

example : projMat v.1 * projMat v.1 = projMat v.1 := projMat_idempotent v

example : expUnitary v (t + u) = expUnitary v t * expUnitary v u :=
  expUnitary_add v t u

example : expUnitary v (2 * Real.pi) = 1 := expUnitary_two_pi v

example (U : Matrix.unitaryGroup (Fin r) ℂ) :
    U * expUnitary v t * U⁻¹ = expUnitary (unitVecMul U v) t :=
  expUnitary_conj v U t

example (x : EuclideanSpace ℂ (Fin r)) : ℝ := pv D x

example (x : EuclideanSpace ℂ (Fin r)) : ℝ := pvX D C x A

example :
    shiftMat r n (expUnitary v t) =
      ∑ i ∈ Finset.range (n + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ i •
        bidegProj r n (projMat v.1) i :=
  shiftMat_expUnitary n v t

example : ∀ c ∈ cyclicPoly r n D, countMat r n P *ᵥ c ∈ cyclicPoly r n D :=
  countMat_maps_cyclicPoly D P

example : ∀ c ∈ cyclicPoly r n D, bidegProj r n P i *ᵥ c ∈ cyclicPoly r n D :=
  bidegProj_maps_cyclicPoly D P i

example :
    bidegProj r n P i * wordSymmetricProjector (r * r) n =
      wordSymmetricProjector (r * r) n * bidegProj r n P i :=
  bidegProj_comm_wordSymmetricProjector_any P i

example (c : cyclicPoly r n D) (hc : polyToLp_symm r n D c = 0) :
    polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
      bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ = 0 :=
  polyToLp_symm_bidegProj_eq_zero D P i c hc

example : regF r n D →ₗ[ℂ] regF r n D := fBideg r n D P i

example (c : cyclicPoly r n D) :
    fBideg r n D P i (polyToLp_symm r n D c) =
      polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
        bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ :=
  fBideg_polyToLp_symm D P i c

example : CMatrix (FIndex r n D) := bidegMatF r n D P i

example : CMatrix (FIndex r n D) := JvMatF r n D v

example :
    shiftMatF r n D (expUnitary v t) =
      ∑ i ∈ Finset.range (n + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ i •
        bidegMatF r n D (projMat v.1) i :=
  shiftMatF_expUnitary n D v t

example (hP : P.IsHermitian) (hPmul : P * P = P) :
    (bidegMatF r n D P i).IsHermitian :=
  bidegMatF_isHermitian D P hP hPmul i

example (hP : P * P = P) :
    bidegMatF r n D P i * bidegMatF r n D P j =
      if i = j then bidegMatF r n D P i else 0 :=
  bidegMatF_mul D P hP i j

example (hP : P * P = P) :
    ∑ i ∈ Finset.range (n + 1), bidegMatF r n D P i = 1 :=
  sum_bidegMatF D P hP

example (j : Fin s) : CMatrix (Word r s) := siteProjHS r s P j

example (T : Finset (Fin s)) : CMatrix (Word r s) := wordProjHS r s P T

example : CMatrix (Word r s) := bidegMatHS r s P j

example : CMatrix (Word r s) := Kv r s P

example :
    diagUnitaryMatrix r s (expUnitary v t) =
      ∑ j ∈ Finset.range (s + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ j •
        bidegMatHS r s (projMat v.1) j :=
  diagUnitaryMatrix_expUnitary s v t

example (hP : P.IsHermitian) (hPmul : P * P = P) :
    (bidegMatHS r s P j).IsHermitian :=
  bidegMatHS_isHermitian P hP hPmul j

example (hP : P * P = P) :
    bidegMatHS r s P i * bidegMatHS r s P j =
      if i = j then bidegMatHS r s P i else 0 :=
  bidegMatHS_mul P hP i j

example (hP : P * P = P) :
    ∑ j ∈ Finset.range (s + 1), bidegMatHS r s P j = 1 :=
  sum_bidegMatHS P hP

example (hP : P * P = P) :
    Kv r s P = ∑ j ∈ Finset.range (s + 1), (j : ℂ) • bidegMatHS r s P j :=
  Kv_eq_sum_bidegMatHS P hP

example (hP : P.IsHermitian) (hPmul : P * P = P) :
    (Kv r s P).IsHermitian :=
  Kv_isHermitian P hP hPmul

example : (JvMatF r n D v).IsHermitian := JvMatF_isHermitian D v

example : CMatrix (FIndex r n D × Word r s) := genProjF r n s D v m

example : (genProjF r n s D v m).IsHermitian := genProjF_isHermitian D v m

example :
    ∑ m ∈ Finset.Icc (-(s : ℤ)) (n : ℤ), genProjF r n s D v m = 1 :=
  sum_genProjF D v

example (B : CMatrix (Word r s)) : CMatrix (EIndex r n s D C × Word r s) :=
  transportHS r n s D C B

example (B : CMatrix (Word r s)) :
    (Wmat r n s D C)ᴴ * transportHS r n s D C B * Wmat r n s D C =
      Matrix.kronecker (1 : CMatrix (FIndex r n D)) B :=
  Wmat_conjTranspose_transportHS D C B

example (B₁ B₂ : CMatrix (Word r s)) :
    transportHS r n s D C (B₁ * B₂) =
      transportHS r n s D C B₁ * transportHS r n s D C B₂ :=
  transportHS_mul D C B₁ B₂

example (B : CMatrix (Word r s)) (hB : B.IsHermitian) :
    (transportHS r n s D C B).IsHermitian :=
  transportHS_isHermitian D C B hB

example : CMatrix (EIndex r n s D C × Word r s) :=
  KvE r n s D C (projMat v.1)

example : CMatrix (EIndex r n s D C) := genProjE r n s D C v m

example (a : ℝ) : CMatrix (EIndex r n s D C) := genProjE_le r n s D C v a

example : CMatrix (EIndex r n s D C) := JvMat r n s D C v

example : CMatrix (EIndex r n s D C × Word r s) := NvMat r n s D C v

end RegressionChecks

end

#print axioms Decoupling.Achievability.projMat_isHermitian
#print axioms Decoupling.Achievability.projMat_idempotent
#print axioms Decoupling.Achievability.expUnitary_add
#print axioms Decoupling.Achievability.expUnitary_two_pi
#print axioms Decoupling.Achievability.expUnitary_conj
#print axioms Decoupling.Achievability.shiftMat_expUnitary
#print axioms Decoupling.Achievability.countMat_maps_cyclicPoly
#print axioms Decoupling.Achievability.bidegProj_maps_cyclicPoly
#print axioms Decoupling.Achievability.bidegProj_comm_wordSymmetricProjector_any
#print axioms Decoupling.Achievability.polyToLp_symm_bidegProj_eq_zero
#print axioms Decoupling.Achievability.fBideg_polyToLp_symm
#print axioms Decoupling.Achievability.bidegMatF_isHermitian
#print axioms Decoupling.Achievability.bidegMatF_mul
#print axioms Decoupling.Achievability.sum_bidegMatF
#print axioms Decoupling.Achievability.shiftMatF_expUnitary
#print axioms Decoupling.Achievability.diagUnitaryMatrix_expUnitary
#print axioms Decoupling.Achievability.bidegMatHS_isHermitian
#print axioms Decoupling.Achievability.bidegMatHS_mul
#print axioms Decoupling.Achievability.sum_bidegMatHS
#print axioms Decoupling.Achievability.Kv_eq_sum_bidegMatHS
#print axioms Decoupling.Achievability.Kv_isHermitian
#print axioms Decoupling.Achievability.JvMatF_isHermitian
#print axioms Decoupling.Achievability.genProjF_isHermitian
#print axioms Decoupling.Achievability.sum_genProjF
#print axioms Decoupling.Achievability.Wmat_conjTranspose_transportHS
#print axioms Decoupling.Achievability.transportHS_mul
#print axioms Decoupling.Achievability.transportHS_isHermitian

end Decoupling.Achievability

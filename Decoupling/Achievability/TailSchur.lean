/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.TailSymmetry

/-!
# Scalar action of the averaged test on irreducible subspaces

Irreducibility is expressed by cyclicity of every nonzero vector in a
block. The scalar follows by taking an eigenvector of the compression
and propagating its eigenvalue to its entire orbit.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT MeasureTheory Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

/-- The orbit of any nonzero vector fixed by the block projection spans
the entire block. -/
def OrbitIrreducible {G X : Type} [Fintype X] (L : G → CMatrix X) (P : CMatrix X) : Prop :=
  ∀ x : X → ℂ, x ≠ 0 → P *ᵥ x = x → ∀ y, P *ᵥ y = y →
    y ∈ Submodule.span ℂ (Set.range (fun g => L g *ᵥ x))

theorem OrbitIrreducible.scalar {G X : Type} [Fintype X] [DecidableEq X]
    {L : G → CMatrix X} {P : CMatrix X} (hirr : OrbitIrreducible L P)
    (hP : 0 ≤ P) (hid : P*P = P)
    {A : CMatrix X} (hA : 0 ≤ A) (hAP : Commute A P) (hc : ∀ g, Commute A (L g)) :
    ∃ t : ℝ, A * P = t • P := by
  by_cases hz : A * P = 0
  · exact ⟨0, by rw [zero_smul, hz]⟩
  have hpos := Matrix.nonneg_iff_posSemidef.mp (hAP.mul_nonneg hA hP)
  obtain ⟨v,t,ht,hv,he⟩ := hpos.isHermitian.exists_eigenvector_of_ne_zero hz
  let x := (A * P) *ᵥ v
  have hx : x ≠ 0 := by
    unfold x
    rw [he]
    exact smul_ne_zero ht hv
  have hxP : P *ᵥ x = x := by
    unfold x
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hAP.eq, Matrix.mul_assoc, hid]
  have hxA : A *ᵥ x = t • x := by
    calc
      _ = (A * P) *ᵥ x := by rw [← Matrix.mulVec_mulVec, hxP]
      _ = t • x := by
        change (A * P) *ᵥ ((A * P) *ᵥ v) = _
        rw [he, Matrix.mulVec_smul]
  refine ⟨t, Matrix.mulVec_injective (funext fun y => ?_)⟩
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  have hy := hirr x hx hxP (P *ᵥ y) (by rw [Matrix.mulVec_mulVec, hid])
  refine Submodule.span_induction (p := fun z _ => A *ᵥ z = t • z) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g,rfl⟩
    rw [Matrix.mulVec_mulVec, (hc g).eq, ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_smul]
  · simp
  · intro u v _ _ hu hv
    rw [Matrix.mulVec_add, hu, hv, smul_add]
  · intro c u _ hu
    rw [Matrix.mulVec_smul, hu, smul_comm]

/-- A single invariant irreducible block of the Haar average acts by the
detection probability in any normalized state supported on that block. -/
theorem tailAverage_scalar {r s h : ℕ} (hr : 0 < r) (D : Mat r) (C : PolarControl r)
    (a : ℝ) (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P*P = P)
    (hcomm : ∀ U, Commute P (occupiedShift s h D C U).1)
    (hirr : OrbitIrreducible (fun U => (occupiedShift s h D C U).1) P)
    (σ : State (EIndex r (s+h) s D C)) (hσ : P * σ.matrix = σ.matrix) :
    tailAverage s h D C a * P =
      (∫ v, (σ.matrix * genProjE_le r (s+h) s D C v (a*h)).trace.re ∂haarVec r) • P := by
  let A := tailAverage s h D C a
  obtain ⟨t,ht⟩ := hirr.scalar hP hid (tailAverage_nonneg s h D C a)
    (tailAverage_commute hr s h D C a P hcomm).symm (tailAverage_commute_shift hr s h D C a)
  have hmul : A * σ.matrix = t • σ.matrix := by
    calc
      _ = A * P * σ.matrix := by rw [Matrix.mul_assoc, hσ]
      _ = _ := by unfold A; rw [ht, Matrix.smul_mul, hσ]
  let L : CMatrix (EIndex r (s+h) s D C) →ₗ[ℝ] ℝ :=
    { toFun := fun X => (σ.matrix * X).trace.re
      map_add' := by intro X Y; simp [Matrix.mul_add]
      map_smul' := by intro c X; simp [Complex.real_smul] }
  have ht' : L A = t := by
    change (σ.matrix * A).trace.re = t
    rw [Matrix.trace_mul_comm, hmul, Matrix.trace_smul, σ.trace_eq_one]
    simp [Complex.real_smul]
  have hL := L.toContinuousLinearMap.integral_comp_comm
    (integrable_genProjE_le hr (s+h) s D C (a*h))
  change (∫ v, (σ.matrix * genProjE_le r (s+h) s D C v (a*h)).trace.re ∂haarVec r) = L A at hL
  rw [hL, ht', ht]

/-- Construct the Haar decomposition from invariant irreducible failure
blocks and their highest-weight spectral laws. Only the support and
moment data of the witnesses remain representation-theoretic. -/
def OccupiedTailBlocks.ofIrreducible {r s h : ℕ} {ι : Type} [Fintype ι]
    (hr : 2 ≤ r) (D : Mat r) (C : PolarControl r) (a : ℝ)
    (P : ι → CMatrix (EIndex r (s+h) s D C))
    (hP : ∀ i, 0 ≤ P i) (hid : ∀ i, P i * P i = P i)
    (hcomm : ∀ i U, Commute (P i) (occupiedShift s h D C U).1)
    (hirr : ∀ i, OrbitIrreducible (fun U => (occupiedShift s h D C U).1) (P i))
    (hres : ∑ i, P i = 1 - occupiedProjection s h D C)
    (σ : ι → State (EIndex r (s+h) s D C)) (hσ : ∀ i, P i * (σ i).matrix = (σ i).matrix)
    (W : ι → TailWitness hr (s+h) s h)
    (hw : ∀ i v k, k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ) →
      (W i).w v k = ((σ i).matrix * genProjE r (s+h) s D C v k).trace.re) :
    OccupiedTailBlocks hr s h D C a ι where
  witness := W
  block := P
  nonneg := hP
  resolution := hres
  good := tailAverage s h D C a * occupiedProjection s h D C
  good_nonneg := by
    have hc := tailAverage_commute (by omega : 0 < r) s h D C a
      (occupiedProjection s h D C) (decoderProjection_commute _ _)
    exact hc.symm.mul_nonneg (tailAverage_nonneg _ _ _ _ _)
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  schur := by
    have he (i : ι) (v : UnitVec r) :
        (W i).detect a v = ((σ i).matrix * genProjE_le r (s+h) s D C v (a*h)).trace.re := by
      rw [TailWitness.detect, genProjE_le, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k hk => hw i v k (Finset.mem_filter.mp hk).1
    simp_rw [he]
    rw [Finset.sum_congr rfl (fun i _ =>
      (tailAverage_scalar (by omega : 0 < r) D C a (P i) (hP i) (hid i) (hcomm i) (hirr i)
        (σ i) (hσ i)).symm), ← Finset.mul_sum, hres, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

end

end Decoupling.Achievability

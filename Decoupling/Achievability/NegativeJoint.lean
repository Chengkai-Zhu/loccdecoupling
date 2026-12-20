/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.NegativeState

/-!
# A simultaneous coordinate state with negative least frequency

Starting with a nonzero minimum-frequency slice at the distinguished
coordinate, successively refine by every other coordinate. A nonzero
slice exists at every step by normalization. Invariance under the
coordinate-line stabilizer is preserved, and ensures that the current
positive operator commutes with the next coordinate projections.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

variable {r s h : ℕ}

/-- A phase on a coordinate axis preserves all coordinate lines. -/
theorem expUnitary_preserves_lines (e : Fin r → UnitVec r)
    (he : ∀ j k, j ≠ k → star (e j).1.ofLp ⬝ᵥ (e k).1.ofLp = 0)
    (j : Fin r) (t : ℝ) (k : Fin r) :
    projMat (unitVecMul (expUnitary (e j) t) (e k)).1 = projMat (e k).1 := by
  by_cases hjk : j = k
  · subst k
    let U := expUnitary (e j) t
    have hc : Commute (U : Mat r) (projMat (e j).1) := by
      unfold U
      rw [expUnitary_val]
      exact (Commute.one_left _).add_left ((Commute.refl _).smul_left _)
    rw [projMat_unitVecMul, hc.eq, Matrix.mul_assoc]
    have hu : (U : Mat r) * ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) = 1 := U.2.2
    rw [hu, Matrix.mul_one]
  · have hfix : unitVecMul (expUnitary (e j) t) (e k) = e k := by
      apply Subtype.ext
      ext i
      change (((expUnitary (e j) t : Mat r) *ᵥ (e k).1.ofLp) i) = _
      rw [expUnitary_val, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, projMat_mulVec, he j k hjk, mul_zero, smul_zero, add_zero]
    rw [hfix]

private theorem genProjE_line_commute (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (v : UnitVec r) (k : ℤ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hU : projMat (unitVecMul U v).1 = projMat v.1) :
    Commute (genProjE r (s+h) s D C v k) (occupiedShift s h D C U).1 := by
  have h := genProjE_equivariant (s+h) s D C v U k
  rw [genProjE_eq_of_projMat_eq _ _ _ _ hU k] at h
  exact h.symm

/-- The coordinate projections commute even before restricting to a block. -/
theorem genProjE_coordinate_commute (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (e : Fin r → UnitVec r)
    (he : ∀ j k, j ≠ k → star (e j).1.ofLp ⬝ᵥ (e k).1.ofLp = 0)
    (i j : Fin r) (k l : ℤ) :
    Commute (genProjE r (s+h) s D C (e i) k) (genProjE r (s+h) s D C (e j) l) := by
  refine Commute.smul_right (Commute.sum_right _ _ _ fun b _ => Commute.smul_right ?_ _) _
  exact genProjE_line_commute s h D C (e i) k _ (expUnitary_preserves_lines e he j _ i)

private theorem exists_nonzero_slice (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (v : UnitVec r) {Q : CMatrix (EIndex r (s+h) s D C)} (hne : Q ≠ 0) :
    ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), Q * genProjE r (s+h) s D C v k ≠ 0 := by
  by_contra! hzero
  apply hne
  calc
    Q = Q * ∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), genProjE r (s+h) s D C v k := by
      rw [sum_genProjE, Matrix.mul_one]
    _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero hzero

private theorem joint_refine (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (e : Fin r → UnitVec r)
    (he : ∀ j k, j ≠ k → star (e j).1.ofLp ⬝ᵥ (e k).1.ofLp = 0)
    (i : Fin r) {m : ℤ} (hm : m ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ))
    (hne : P * genProjE r (s+h) s D C (e i) m ≠ 0) (S : Finset (Fin r)) :
    ∃ (Q : CMatrix (EIndex r (s+h) s D C)) (ν : Fin r → ℤ),
      0 ≤ Q ∧ Q ≠ 0 ∧ P * Q = Q ∧ ν i = m ∧
      (∀ j, j = i ∨ j ∈ S → ν j ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ) ∧
        genProjE r (s+h) s D C (e j) (ν j) * Q = Q) ∧
      (∀ U, (∀ j, projMat (unitVecMul U (e j)).1 = projMat (e j).1) →
        Commute Q (occupiedShift s h D C U).1) := by
  induction S using Finset.induction_on with
  | empty =>
    let E := genProjE r (s+h) s D C (e i) m
    have hPE : Commute P E := genProjE_commute s h D C _ _ _ hc
    refine ⟨P * E, fun _ => m, hPE.mul_nonneg hP (genProjE_pos _ _ _ _).nonneg,
      hne, by rw [← Matrix.mul_assoc, hid], rfl, ?_, ?_⟩
    · intro j hj
      have hji : j = i := by simpa using hj
      subst j
      refine ⟨hm, ?_⟩
      change E * (P * E) = _
      have hE : E * E = E := genProjE_idempotent s h D C _ _
      rw [← Matrix.mul_assoc, ← hPE.eq, Matrix.mul_assoc, hE]
    · intro U hU
      exact (hc U).mul_left (genProjE_line_commute s h D C (e i) m U (hU i))
  | @insert j S hj ih =>
    obtain ⟨Q,ν,hQ,hQ0,hPQ,hνi,hν,hQU⟩ := ih
    by_cases hji : j = i
    · refine ⟨Q,ν,hQ,hQ0,hPQ,hνi,fun l hl => hν l ?_,hQU⟩
      simpa [hji] using hl
    obtain ⟨k,hk,hk0⟩ := exists_nonzero_slice s h D C (e j) hQ0
    let E := genProjE r (s+h) s D C (e j) k
    have hQE : Commute Q E := by
      unfold E genProjE
      exact Commute.smul_right (Commute.sum_right _ _ _ fun b _ =>
        (hQU _ (expUnitary_preserves_lines e he j _)).smul_right _) _
    refine ⟨Q * E, Function.update ν j k,
      hQE.mul_nonneg hQ (genProjE_pos _ _ _ _).nonneg, hk0,
      by rw [← Matrix.mul_assoc, hPQ], by rw [Function.update_of_ne (Ne.symm hji), hνi], ?_, ?_⟩
    · intro l hl
      by_cases hlj : l = j
      · subst l
        rw [Function.update_self]
        refine ⟨hk, ?_⟩
        change E * (Q * E) = _
        have hE : E * E = E := genProjE_idempotent s h D C _ _
        rw [← Matrix.mul_assoc, ← hQE.eq, Matrix.mul_assoc, hE]
      · obtain ⟨hl',hfix⟩ := hν l (by simpa [hlj] using hl)
        rw [Function.update_of_ne hlj]
        exact ⟨hl', by rw [← Matrix.mul_assoc, hfix]⟩
    · intro U hU
      exact (hQU U hU).mul_left (genProjE_line_commute s h D C (e j) k U (hU j))

/-- Simultaneous integer weights for orthogonal coordinate directions.
The prescribed coordinate realizes the smallest frequency of the entire
block. The normalized state is invariant under the coordinate torus. -/
theorem exists_joint_negative_state (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (e : Fin r → UnitVec r) (he : ∀ j k, j ≠ k → star (e j).1.ofLp ⬝ᵥ (e k).1.ofLp = 0)
    (i : Fin r) (hneg : ∃ v : UnitVec r, ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 ∧ P * genProjE r (s+h) s D C v k ≠ 0) :
    ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
    ∃ m ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), m < 0 ∧
    (∀ v : UnitVec r, ∀ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), k < m →
      (σ.matrix * genProjE r (s+h) s D C v k).trace.re = 0) ∧
    (∃ ν : Fin r → ℤ, ν i = m ∧ (∀ j, m ≤ ν j) ∧
      ∀ j, (σ.matrix * JvMat r (s+h) s D C (e j)).trace.re = ν j) ∧
    (∀ U, (∀ j, projMat (unitVecMul U (e j)).1 = projMat (e j).1) →
      Commute σ.matrix (occupiedShift s h D C U).1) := by
  obtain ⟨m,hm,hm0,hne,hlo⟩ := exists_minimal_frequency s h D C P hc (e i) hneg
  obtain ⟨Q,ν,hQ,hQ0,hPQ,hνi,hν,hQU⟩ := joint_refine D C P hP hid hc e he i hm hne Finset.univ
  have hνj (j : Fin r) := hν j (Or.inr (Finset.mem_univ j))
  have hpos := Matrix.nonneg_iff_posSemidef.mp hQ
  have ht : Q.trace.re ≠ 0 := by
    intro hz
    exact hQ0 ((Matrix.PosSemidef.trace_eq_zero_iff hpos).mp
      (Complex.ext hz hpos.trace_nonneg.2.symm))
  let σ := State.normalizePSD Q hpos ht
  have hσ : σ.matrix = (Q.trace.re)⁻¹ • Q := State.normalizePSD_matrix _ _ _
  have hright (A : CMatrix (EIndex r (s+h) s D C)) (hA : A.PosSemidef) (hfix : A * Q = Q) :
      σ.matrix * A = σ.matrix := by
    have heq := congrArg Matrix.conjTranspose hfix
    rw [Matrix.conjTranspose_mul, hpos.isHermitian.eq, hA.isHermitian.eq] at heq
    rw [hσ, Matrix.smul_mul, heq]
  refine ⟨σ, by rw [hσ, Matrix.mul_smul, hPQ], m, hm, hm0, ?_,
    ⟨ν,hνi,?_,?_⟩, ?_⟩
  · intro v k hk hlt
    have hfix := hright P (Matrix.nonneg_iff_posSemidef.mp hP) hPQ
    rw [← hfix, Matrix.mul_assoc, hlo v k hk hlt]
    simp
  · intro j
    by_contra! hlt
    have hz := hlo (e j) (ν j) (hνj j).1 hlt
    have heq := congrArg (fun M => M * Q) hz
    rw [Matrix.mul_assoc, (hνj j).2, hPQ, Matrix.zero_mul] at heq
    exact hQ0 heq
  · intro j
    exact JvMat_trace_of_frequency D C σ (e j) (hνj j).1
      (hright _ (genProjE_pos _ _ _ _) (hνj j).2)
  · intro U hU
    rw [hσ]
    exact (hQU U hU).smul_left _

end

end Decoupling.Achievability

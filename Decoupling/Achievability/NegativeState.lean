/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.NegativeProjection

/-!
# The minimal negative frequency on an invariant block

The minimum is taken over the whole fundamental frequency window.
Transitivity puts it at a prescribed direction. Normalizing the intersection
of that frequency and the block gives a state invariant under every unitary
preserving the line of the direction.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

variable {r n s h : ℕ}

/-- Once a frequency is present on an invariant block, it is present along
every direction. -/
theorem genProjE_nonzero_direction (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (u v : UnitVec r) (k : ℤ) (hne : P * genProjE r (s+h) s D C u k ≠ 0) :
    P * genProjE r (s+h) s D C v k ≠ 0 := by
  obtain ⟨U,rfl⟩ := exists_unitVecMul_eq v u
  let L := shiftMatE r (s+h) s D C U
  have hL : L * Lᴴ = 1 := (shiftMatE_mem_unitaryGroup r (s+h) s D C U).2
  have he : genProjE r (s+h) s D C (unitVecMul U v) k =
      L * genProjE r (s+h) s D C v k * Lᴴ := by
    rw [show L * genProjE r (s+h) s D C v k =
      genProjE r (s+h) s D C (unitVecMul U v) k * L from genProjE_equivariant _ _ _ _ _ _ _,
      Matrix.mul_assoc, hL, Matrix.mul_one]
  intro hz
  apply hne
  have hc' : P * L = L * P := (hc U).eq
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc', Matrix.mul_assoc L, hz,
    Matrix.mul_zero, Matrix.zero_mul]

theorem exists_minimal_frequency (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (e : UnitVec r) (hneg : ∃ v : UnitVec r, ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 ∧ P * genProjE r (s+h) s D C v k ≠ 0) :
    ∃ m ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), m < 0 ∧
      P * genProjE r (s+h) s D C e m ≠ 0 ∧
      ∀ v : UnitVec r, ∀ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), k < m →
        P * genProjE r (s+h) s D C v k = 0 := by
  classical
  let S := (Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)).filter fun k =>
    P * genProjE r (s+h) s D C e k ≠ 0
  obtain ⟨v,k,hk,hk0,hkv⟩ := hneg
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk, genProjE_nonzero_direction s h D C P hc v e k hkv⟩
  have hS : S.Nonempty := ⟨k,hkS⟩
  obtain ⟨hm,hme⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, hm, (S.min'_le k hkS).trans_lt hk0, hme, fun w j hj hlt => ?_⟩
  by_contra hne
  exact hlt.not_ge (S.min'_le j (Finset.mem_filter.mpr
    ⟨hj, genProjE_nonzero_direction s h D C P hc w e j hne⟩))

/-- If the state's support lies in a single frequency then its first
moment equals that frequency, by positivity and normalization. -/
theorem JvMat_trace_of_frequency (D : Mat r) (C : PolarControl r)
    (σ : State (EIndex r n s D C)) (v : UnitVec r)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(s:ℤ)) (n:ℤ))
    (hfix : σ.matrix * genProjE r n s D C v m = σ.matrix) :
    (σ.matrix * JvMat r n s D C v).trace.re = m := by
  let I := Finset.Icc (-(s:ℤ)) (n:ℤ)
  let w (k : ℤ) := (σ.matrix * genProjE r n s D C v k).trace.re
  have h0 (k : ℤ) : 0 ≤ w k := trace_mul_posSemidef_re_nonneg σ.pos (genProjE_pos D C v k)
  have hsum : ∑ k ∈ I, w k = 1 := by
    unfold w I
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_genProjE, Matrix.mul_one,
      σ.trace_eq_one, Complex.one_re]
  have hw : w m = 1 := by unfold w; rw [hfix, σ.trace_eq_one, Complex.one_re]
  have he : ∑ k ∈ I.erase m, w k = 0 := by rw [Finset.sum_erase_eq_sub hm, hsum, hw, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).mp he
  rw [JvMat, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single_of_mem m hm]
  · rw [Matrix.mul_smul, hfix, Matrix.trace_smul, σ.trace_eq_one]
    simp
  · intro k hk hkm
    have hzk := hz k (Finset.mem_erase.mpr ⟨hkm,hk⟩)
    unfold w at hzk
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [Complex.mul_re, hzk]

/-- A minimum-frequency state in the invariant block. The invariance
condition allows a phase on the distinguished direction. -/
theorem exists_negative_state (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1) (e : UnitVec r)
    (hneg : ∃ v : UnitVec r, ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 ∧ P * genProjE r (s+h) s D C v k ≠ 0) :
    ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
    ∃ m ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), m < 0 ∧
    (∀ v : UnitVec r, ∀ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), k < m →
      (σ.matrix * genProjE r (s+h) s D C v k).trace.re = 0) ∧
    (σ.matrix * JvMat r (s+h) s D C e).trace.re = m ∧
    (∀ U, projMat (unitVecMul U e).1 = projMat e.1 →
      Commute σ.matrix (occupiedShift s h D C U).1) := by
  obtain ⟨m,hm,hm0,hne,hlo⟩ := exists_minimal_frequency s h D C P hc e hneg
  let E := genProjE r (s+h) s D C e m
  let M := P * E
  have hE := genProjE_commute s h D C e m P hc
  have hM : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (hE.mul_nonneg hP (genProjE_pos D C e m).nonneg)
  have ht : M.trace.re ≠ 0 := by
    intro hz
    apply hne
    exact (Matrix.PosSemidef.trace_eq_zero_iff hM).mp (Complex.ext hz hM.trace_nonneg.2.symm)
  let σ := State.normalizePSD M hM ht
  have hσ : σ.matrix = (M.trace.re)⁻¹ • (P * E) := State.normalizePSD_matrix _ _ _
  have hPE : P * E = E * P := hE.eq
  refine ⟨σ, ?_, m, hm, hm0, ?_, JvMat_trace_of_frequency D C σ e hm ?_, ?_⟩
  · rw [hσ, Matrix.mul_smul, ← Matrix.mul_assoc, hid]
  · intro v k hk hlt
    rw [hσ, hPE, Matrix.smul_mul, Matrix.mul_assoc, hlo v k hk hlt]
    simp
  · have heid : E * E = E := genProjE_idempotent s h D C e m
    change σ.matrix * E = σ.matrix
    rw [hσ, Matrix.smul_mul, Matrix.mul_assoc, heid]
  · intro U hU
    have hcomm : Commute E (occupiedShift s h D C U).1 := by
      have he := genProjE_equivariant (s+h) s D C e U m
      rw [genProjE_eq_of_projMat_eq (s+h) s D C hU m] at he
      exact he.symm
    rw [hσ]
    exact ((hc U).mul_left hcomm).smul_left _

end

end Decoupling.Achievability

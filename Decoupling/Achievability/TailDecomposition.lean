/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.TailSchur

/-!
# Decomposing the failure projection

Finite-dimensional unitary invariance permits splitting an orthogonal
projection into two strictly smaller invariant orthogonal projections
whenever one of its nonzero vectors fails to generate the whole block.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT MeasureTheory Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]

/-- Orthogonal projection onto a submodule, in ordinary column coordinates.
A full-column basis matrix has positive definite Gram matrix. -/
private theorem exists_subspace_projection (S : Submodule ℂ (X → ℂ)) :
    ∃ Q : CMatrix X, 0 ≤ Q ∧ Q * Q = Q ∧ ∀ y, Q *ᵥ y = y ↔ y ∈ S := by
  let b := Module.finBasis ℂ S
  let A : Matrix X (Fin (Module.finrank ℂ S)) ℂ := Matrix.of fun i j => (b j).1 i
  have hcol : A.col = S.subtype ∘ b := rfl
  have hinj : Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff, hcol]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have hrange : LinearMap.range A.mulVecLin = S := by
    rw [Matrix.range_mulVecLin, hcol, Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hG : (Aᴴ * A).PosDef := by
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : CMatrix X).PosDef).conjTranspose_mul_mul_same hinj
  let Q := A * (Aᴴ * A)⁻¹ * Aᴴ
  have hfix : Q * A = A := by
    unfold Q
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.mul_one]
  have hid : Q * Q = Q := by
    change Q * (A * (Aᴴ * A)⁻¹ * Aᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfix]
  refine ⟨Q, (hG.inv.posSemidef.mul_mul_conjTranspose_same A).nonneg, hid, fun y => ?_⟩
  rw [← hrange]
  constructor
  · intro hy
    refine ⟨(Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ y), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact hy
  · rintro ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hfix]

private theorem invariant_cyclic_split (L : G →* Matrix.unitaryGroup X ℂ)
    {P : CMatrix X} (hc : ∀ g, Commute P (L g).1)
    (hn : ¬ OrbitIrreducible (fun g => (L g).1) P) :
    ∃ Q : CMatrix X, 0 ≤ Q ∧ Q * Q = Q ∧ Q ≠ 0 ∧ P * Q = Q ∧ Q ≠ P ∧
      ∀ g, Commute Q (L g).1 := by
  unfold OrbitIrreducible at hn
  push Not at hn
  obtain ⟨x,hx,hPx,y,hPy,hy⟩ := hn
  let S := Submodule.span ℂ (Set.range fun g => (L g).1 *ᵥ x)
  have hxS : x ∈ S := Submodule.subset_span ⟨1, by dsimp only; rw [map_one]; exact Matrix.one_mulVec _⟩
  have hS (z : X → ℂ) (hz : z ∈ S) : P *ᵥ z = z := by
    refine Submodule.span_induction (p := fun z _ => P *ᵥ z = z) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨g,rfl⟩
      rw [Matrix.mulVec_mulVec, (hc g).eq, ← Matrix.mulVec_mulVec, hPx]
    · simp
    · intro u v _ _ hu hv
      rw [Matrix.mulVec_add, hu, hv]
    · intro c u _ hu
      rw [Matrix.mulVec_smul, hu]
  have hinv (g : G) (z : X → ℂ) (hz : z ∈ S) : (L g).1 *ᵥ z ∈ S := by
    refine Submodule.span_induction (p := fun z _ => (L g).1 *ᵥ z ∈ S) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span ⟨g*k, by dsimp only; rw [map_mul, Matrix.mulVec_mulVec]; rfl⟩
    · simp
    · intro u v _ _ hu hv
      rw [Matrix.mulVec_add]
      exact S.add_mem hu hv
    · intro c u _ hu
      rw [Matrix.mulVec_smul]
      exact S.smul_mem c hu
  obtain ⟨Q,hQ,hid,hfix⟩ := exists_subspace_projection S
  have hmem (v : X → ℂ) : Q *ᵥ v ∈ S :=
    (hfix _).mp (by rw [Matrix.mulVec_mulVec, hid])
  have hPQ : P * Q = Q := by
    apply Matrix.mulVec_injective
    ext1 v
    rw [← Matrix.mulVec_mulVec]
    exact hS _ (hmem v)
  have hneq : Q ≠ 0 := by
    intro hz
    have he := (hfix _).mpr hxS
    rw [hz, Matrix.zero_mulVec] at he
    exact hx he.symm
  have hneP : Q ≠ P := fun e => hy ((hfix y).mp (by rw [e, hPy]))
  refine ⟨Q,hQ,hid,hneq,hPQ,hneP, fun g => ?_⟩
  have hcomp (u : G) : Q * (L u).1 * Q = (L u).1 * Q := by
    apply Matrix.mulVec_injective
    ext1 v
    simp only [← Matrix.mulVec_mulVec]
    exact (hfix _).mpr (hinv u _ (hmem v))
  have hback := congrArg Matrix.conjTranspose (hcomp g⁻¹)
  rw [map_inv] at hback
  change (Q * (L g).1ᴴ * Q)ᴴ = ((L g).1ᴴ * Q)ᴴ at hback
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (Matrix.nonneg_iff_posSemidef.mp hQ).isHermitian.eq, ← Matrix.mul_assoc, hcomp] at hback
  exact hback.symm

omit [DecidableEq X] in
private theorem strict_subprojection_rank {P Q : CMatrix X}
    (hid : Q * Q = Q) (hpq : P * Q = Q) (hqp : Q * P = Q) (hne : Q ≠ P) :
    Q.rank < P.rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨Q *ᵥ x, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hpq]⟩
  · intro h
    apply hne
    rw [← hqp]
    apply Matrix.mulVec_injective
    ext1 x
    obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self P.mulVecLin x)
    simp only [Matrix.mulVecLin_apply] at hy
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hid]

/-- Decompose any invariant orthogonal projection of a finite-dimensional
unitary representation into a sum of nonzero irreducible subprojections. -/
theorem invariant_projection_decomposition (L : G →* Matrix.unitaryGroup X ℂ)
    (P : CMatrix X) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ g, Commute P (L g).1) :
    ∃ (m : ℕ) (B : Fin m → CMatrix X), (∑ i, B i) = P ∧
      ∀ i, 0 ≤ B i ∧ B i * B i = B i ∧ B i ≠ 0 ∧ P * B i = B i ∧
        (∀ g, Commute (B i) (L g).1) ∧ OrbitIrreducible (fun g => (L g).1) (B i) := by
  induction hk : P.rank using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hz : P = 0
    · exact ⟨0, Fin.elim0, by simp [hz], fun i => Fin.elim0 i⟩
    by_cases hi : OrbitIrreducible (fun g => (L g).1) P
    · exact ⟨1, fun _ => P, by simp, fun _ => ⟨hP,hid,hz,hid,hc,hi⟩⟩
    obtain ⟨Q,hQ,hidQ,hQ0,hPQ,hne,hcQ⟩ := invariant_cyclic_split L hc hi
    have hp := (Matrix.nonneg_iff_posSemidef.mp hP).isHermitian.eq
    have hq := (Matrix.nonneg_iff_posSemidef.mp hQ).isHermitian.eq
    have hQP : Q * P = Q := by
      simpa only [Matrix.conjTranspose_mul, hp, hq] using congrArg Matrix.conjTranspose hPQ
    have hPR : P * (P-Q) = P-Q := by rw [Matrix.mul_sub, hid, hPQ]
    have hRP : (P-Q) * P = P-Q := by rw [Matrix.sub_mul, hid, hQP]
    have hidR : (P-Q) * (P-Q) = P-Q := by
      rw [Matrix.mul_sub, hRP, Matrix.sub_mul, hPQ, hidQ, sub_self, sub_zero]
    have hR : 0 ≤ P-Q := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (P-Q)
      rw [Matrix.conjTranspose_sub, hp, hq, hidR] at h
      exact h.nonneg
    have hnR : P-Q ≠ P := by simpa using hQ0
    obtain ⟨m,B,hB,hb⟩ := ih Q.rank (by rw [← hk]; exact strict_subprojection_rank hidQ hPQ hQP hne)
      Q hQ hidQ hcQ rfl
    obtain ⟨n,E,hE,he⟩ := ih (P-Q).rank
      (by rw [← hk]; exact strict_subprojection_rank hidR hPR hRP hnR)
      (P-Q) hR hidR (fun g => (hc g).sub_left (hcQ g)) rfl
    refine ⟨m+n, Fin.append B E, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hB, hE]
      abel
    · intro i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb i
        exact ⟨h₁,h₂,h₃,by rw [← h₄, ← Matrix.mul_assoc, hPQ],h₅,h₆⟩
      | right i =>
        rw [Fin.append_right]
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := he i
        exact ⟨h₁,h₂,h₃,by rw [← h₄, ← Matrix.mul_assoc, hPR],h₅,h₆⟩

/-- The actual failure projection admits an invariant irreducible
decomposition. This step requires no highest-weight classification. -/
theorem occupied_failure_decomposition {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    ∃ (m : ℕ) (B : Fin m → CMatrix (EIndex r (s+h) s D C)),
      (∑ i, B i) = 1 - occupiedProjection s h D C ∧
      ∀ i, 0 ≤ B i ∧ B i * B i = B i ∧ B i ≠ 0 ∧
        (1 - occupiedProjection s h D C) * B i = B i ∧
        (∀ U, Commute (B i) (occupiedShift s h D C U).1) ∧
        OrbitIrreducible (fun U => (occupiedShift s h D C U).1) (B i) := by
  apply invariant_projection_decomposition (occupiedShift s h D C)
  · exact sub_nonneg.mpr (decoderProjection_le_one _ _)
  · unfold occupiedProjection
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      decoderProjection_idempotent, sub_self, sub_zero]
  · exact fun U => (Commute.one_left _).sub_left (decoderProjection_commute _ _ U)

/-- It suffices to provide the weight witness separately on each nonzero
invariant irreducible subprojection of the failure space. -/
theorem occupiedTailBlocks_nonempty {r : ℕ} (hr : 2 ≤ r) (s h : ℕ)
    (D : Mat r) (C : PolarControl r) (a : ℝ)
    (hweight : ∀ P : CMatrix (EIndex r (s+h) s D C), 0 ≤ P → P * P = P → P ≠ 0 →
      (1 - occupiedProjection s h D C) * P = P →
      (∀ U, Commute P (occupiedShift s h D C U).1) →
      OrbitIrreducible (fun U => (occupiedShift s h D C U).1) P →
      ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
        ∃ W : TailWitness hr (s+h) s h, ∀ v k, k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ) →
          W.w v k = (σ.matrix * genProjE r (s+h) s D C v k).trace.re) :
    ∃ m : ℕ, Nonempty (OccupiedTailBlocks hr s h D C a (Fin m)) := by
  obtain ⟨m,B,hres,hB⟩ := occupied_failure_decomposition s h D C
  have hw (i : Fin m) :=
    hweight (B i) (hB i).1 (hB i).2.1 (hB i).2.2.1 (hB i).2.2.2.1
      (hB i).2.2.2.2.1 (hB i).2.2.2.2.2
  choose σ hσ W hW using hw
  exact ⟨m, ⟨OccupiedTailBlocks.ofIrreducible hr D C a B (fun i => (hB i).1)
    (fun i => (hB i).2.1) (fun i => (hB i).2.2.2.2.1) (fun i => (hB i).2.2.2.2.2)
    hres σ hσ W hW⟩⟩

end

end Decoupling.Achievability

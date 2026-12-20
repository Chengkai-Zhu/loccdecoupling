import Decoupling.Achievability.FiniteControl
import Decoupling.Achievability.FiniteExponential
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Embedding controlled generators in the laboratory

An isometry from the support to one physical pair extends a generator by
zero on the complement. Its exponential acts correctly on the support.
The register phase is applied on Alice's side once per tensor power.
-/

open QIT Matrix Decoupling.Representation
open scoped Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r M : ℕ}

/-- Extending by zero does not increase the operator norm. -/
theorem embedding_norm_le (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (B : Mat r) :
    ‖E * B * Eᴴ‖ ≤ ‖B‖ := by
  have h1 : ‖(1 : Mat r)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ by simp)
  have hu : ‖E‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hE]
    exact h1
  calc
    _ ≤ (‖E‖ * ‖B‖) * ‖Eᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B‖ * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = _ := by ring

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem embedding_hermitian (E : Matrix (a × b) (Fin r) ℂ) (B : Mat r) (hB : B.IsHermitian) :
    (E * B * Eᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, hB.eq, Matrix.mul_assoc]

private theorem exp_intertwines {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (A : CMatrix X) (B : CMatrix Y)
    (E : Matrix X Y ℂ) (h : A * E = E * B) :
    NormedSpace.exp A * E = E * NormedSpace.exp B := by
  have hp (k : ℕ) : A ^ k * E = E * B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  let L := mulRightLinearMap X ℂ E
  let R := mulLeftLinearMap Y ℂ E
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map L
    L.continuous_of_finiteDimensional
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map R
    R.continuous_of_finiteDimensional
  simp only [L, R, Function.comp_def, mulRightLinearMap_apply,
    mulLeftLinearMap_apply, Matrix.smul_mul, Matrix.mul_smul, hp] at h1 h2
  exact h1.unique h2

/-- The exponential of the extension restricts to the support exponential. -/
theorem embedding_exp (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (B : Mat r) :
    NormedSpace.exp (Complex.I • (E * B * Eᴴ)) * E =
      E * NormedSpace.exp (Complex.I • B) := by
  apply exp_intertwines
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hE, Matrix.mul_one]

private def wires {X Y : Type} (s : ℕ) (F : Fin M → Matrix X Y ℂ) :
    Matrix (Fin M × (Fin s → X)) (Fin M × (Fin s → Y)) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then ∏ j, F p.1 (p.2 j) (q.2 j) else 0

private theorem wires_mul {X Y Z : Type} [Fintype Y] (s : ℕ)
    (F : Fin M → Matrix X Y ℂ) (G : Fin M → Matrix Y Z ℂ) :
    wires s F * wires s G = wires s (fun l ↦ F l * G l) := by
  ext ⟨l,x⟩ ⟨k,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases hl : l = k
  · subst k
    simp only [wires, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm
  simp [wires, hl, ite_mul]

private theorem wires_adjoint {X Y : Type} (s : ℕ) (F : Fin M → Matrix X Y ℂ) :
    (wires s F)ᴴ = wires s (fun l ↦ (F l)ᴴ) := by
  ext ⟨l,x⟩ ⟨k,y⟩
  by_cases hl : l = k
  · subst k
    simp [wires, star_prod]
  simp [wires, hl, Ne.symm hl]

private theorem wires_one {X : Type} [DecidableEq X] (s M : ℕ) :
    wires s (fun _ : Fin M ↦ (1 : CMatrix X)) = 1 := by
  ext ⟨l,x⟩ ⟨k,y⟩
  simp [wires, Matrix.one_apply, Finset.prod_boole, funext_iff, ite_and]

private def labOrder (a b : Type) (s M : ℕ) :
    (Fin M × (Fin s → a)) × (Fin s → b) ≃ Fin M × (Fin s → a × b) where
  toFun p := (p.1.1, fun j ↦ (p.1.2 j, p.2 j))
  invFun p := ((p.1, fun j ↦ (p.2 j).1), fun j ↦ (p.2 j).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Embed the retained word in physical pairs, with the control on Alice's side. -/
def controlEmbedding (E : Matrix (a × b) (Fin r) ℂ) (s M : ℕ) :
    Matrix ((Fin M × (Fin s → a)) × (Fin s → b)) (Fin M × Word r s) ℂ :=
  (wires s (fun _ : Fin M ↦ E)).submatrix (labOrder a b s M) id

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem controlEmbedding_apply (E : Matrix (a × b) (Fin r) ℂ) (s M : ℕ)
    (u : (Fin M × (Fin s → a)) × (Fin s → b)) (v : Fin M × Word r s) :
    controlEmbedding E s M u v =
      if u.1.1 = v.1 then ∏ j, E (u.1.2 j, u.2 j) (v.2 j) else 0 := rfl

omit [DecidableEq a] [DecidableEq b] in
theorem controlEmbedding_isometry (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (s M : ℕ) : (controlEmbedding E s M)ᴴ * controlEmbedding E s M = 1 := by
  rw [controlEmbedding, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, wires_adjoint, wires_mul, hE, wires_one]

/-- The scalar phase from each retained site accumulates locally on the label. -/
def controlPhase (a : Type) [DecidableEq a] (s : ℕ) (z : Fin M → ℂ) :
    CMatrix (Fin M × (Fin s → a)) :=
  Matrix.diagonal fun i ↦ (z i.1)^s

theorem controlPhase_unitary (a : Type) [Fintype a] [DecidableEq a] (s : ℕ)
    (z : Fin M → ℂ) (hz : ∀ l, ‖z l‖ = 1) :
    controlPhase a s z ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, controlPhase,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext l
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_pow, hz, one_pow, Complex.ofReal_one]

private theorem phase_wires (s : ℕ) (H : Fin M → CMatrix (a × b)) (z : Fin M → ℂ) :
    Matrix.kronecker (controlPhase a s z) (1 : CMatrix (Fin s → b)) *
      NormedSpace.exp (Complex.I • controlHamiltonian s H) =
    (wires s (fun l ↦ z l • NormedSpace.exp (Complex.I • H l))).submatrix
      (labOrder a b s M) (labOrder a b s M) := by
  unfold controlPhase Matrix.kronecker
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  ext ⟨⟨l,x⟩,u⟩ ⟨⟨k,y⟩,v⟩
  rw [Matrix.diagonal_mul, exp_controlHamiltonian_apply]
  simp [wires, labOrder, mul_ite, Finset.prod_mul_distrib]

omit [DecidableEq a] [DecidableEq b] in
private theorem wire_embedding (E : Matrix (a × b) (Fin r) ℂ) (s : ℕ)
    (Y : Fin M → CMatrix (a × b)) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (he : ∀ l, Y l * E = E * (x l : Mat r)) :
    (wires s Y).submatrix (labOrder a b s M) (labOrder a b s M) * controlEmbedding E s M =
      controlEmbedding E s M * finiteGate s x := by
  have hx : finiteGate s x = wires s (fun l ↦ (x l : Mat r)) := rfl
  rw [hx, controlEmbedding, Matrix.submatrix_mul_equiv]
  conv_rhs =>
    rhs
    rw [← Matrix.submatrix_id_id (wires s (fun l ↦ (x l : Mat r)))]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, wires_mul, wires_mul]
  simp only [he]

/-- Under the local phase and the simulated Hamiltonian, the embedded input
evolves exactly by the finite controlled gate. -/
theorem phase_exp_control_embedding (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (s : ℕ) (B : Fin M → Mat r) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (z : Fin M → ℂ) (hx : ∀ l, (x l : Mat r) = z l • NormedSpace.exp (Complex.I • B l)) :
    Matrix.kronecker (controlPhase a s z) (1 : CMatrix (Fin s → b)) *
      NormedSpace.exp (Complex.I • controlHamiltonian s (fun l ↦ E * B l * Eᴴ)) *
      controlEmbedding E s M = controlEmbedding E s M * finiteGate s x := by
  rw [phase_wires]
  apply wire_embedding
  intro l
  rw [Matrix.smul_mul, embedding_exp E hE, hx, Matrix.mul_smul]

/-- Specialization when no control-dependent phase is required. -/
theorem exp_control_embedding (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (s : ℕ) (B : Fin M → Mat r) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (hx : ∀ l, (x l : Mat r) = NormedSpace.exp (Complex.I • B l)) :
    NormedSpace.exp (Complex.I • controlHamiltonian s (fun l ↦ E * B l * Eᴴ)) *
      controlEmbedding E s M = controlEmbedding E s M * finiteGate s x := by
  have h := phase_exp_control_embedding E hE s B x (fun _ ↦ 1) (by simpa using hx)
  have he : controlPhase a s (fun _ : Fin M ↦ 1) = 1 := by simp [controlPhase]
  rw [he, Matrix.kronecker, Matrix.one_kronecker_one, Matrix.one_mul] at h
  exact h

end
end Decoupling.Achievability

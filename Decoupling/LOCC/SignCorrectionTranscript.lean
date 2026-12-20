import Decoupling.LOCC.SignCorrectionStage

/-!
# Exact parity transcript weights for the ideal correction loop

A path specifies the gates actually attempted and their observed parities.
Each attempt uses a fresh ideal weak pair. The branch below sums precisely
the two Kraus outcomes with the specified parity, retaining the reference.
-/

open QIT Matrix

namespace Decoupling.LOCC.SignTranscript
noncomputable section

variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r]

/-- Unnormalized state of one parity event, including the reference. -/
def branch (x : ℝ) (A : CMatrix a) (B : CMatrix b) (p : Fin 2)
    (X : CMatrix (r × (a × b))) : CMatrix (r × (a × b)) :=
  ∑ m : Fin 2, ∑ n : Fin 2, if outcomeParity m n = p then
    referenceStageKraus A B m n * Matrix.kronecker X (weakPair x).state.matrix *
      (referenceStageKraus A B m n)ᴴ else 0

private theorem sum_parity {s : Type} (F : ℝ → CMatrix s) (p : Fin 2) (c : ℂ) :
    (∑ m : Fin 2, ∑ n : Fin 2, if outcomeParity m n = p then
      (c / 4) • F (outcomeSign m n) else 0) = (c / 2) • F (outcomeSign 0 p) := by
  have hc : c / 4 + c / 4 = c / 2 := by ring
  fin_cases p <;> simp [Fin.sum_univ_two, outcomeParity, ← add_smul, hc]

theorem branch_smul_state (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (p : Fin 2) (c : ℂ) (τ : State (r × (a × b))) :
    ∃ σ : State (r × (a × b)), branch x A B p (c • τ.matrix) = (c / 2) • σ.matrix := by
  let U := Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign 0 p * x) A B)
  have hU : U ∈ Matrix.unitaryGroup (r × (a × b)) ℂ := by
    have h1 : (1 : CMatrix r) ∈ Matrix.unitaryGroup r ℂ := by simp
    simpa [U, Matrix.kronecker] using Matrix.kronecker_mem_unitary h1
      (rotationGate_mem_unitaryGroup (outcomeSign 0 p * x) A B hA hA2 hB hB2)
  refine ⟨(unitaryChannel U hU).applyState τ, ?_⟩
  change branch x A B p (c • τ.matrix) = (c / 2) • (unitaryChannel U hU).map τ.matrix
  rw [unitaryChannel_map]
  have hmn (m n : Fin 2) :
      referenceStageKraus A B m n * Matrix.kronecker (c • τ.matrix) (weakPair x).state.matrix *
        (referenceStageKraus A B m n)ᴴ =
      (c / 4) • (Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign m n * x) A B) *
        τ.matrix *
        (Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign m n * x) A B))ᴴ) := by
    rw [show Matrix.kronecker (c • τ.matrix) (weakPair x).state.matrix =
        c • Matrix.kronecker τ.matrix (weakPair x).state.matrix from Matrix.smul_kronecker _ _ _,
      Matrix.mul_smul, Matrix.smul_mul, stageBranch_action_with_reference,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul]
    congr 1
    norm_num
    ring
  simp only [branch, hmn]
  exact sum_parity (fun s ↦ Matrix.kronecker (1 : CMatrix r) (rotationGate (s * x) A B) *
    τ.matrix * (Matrix.kronecker (1 : CMatrix r) (rotationGate (s * x) A B))ᴴ) p c

/-- The gates and observed parities along any specified path, in time order. -/
def run (X : CMatrix (r × (a × b))) : List (Gate a b × Fin 2) → CMatrix (r × (a × b))
  | [] => X
  | ((x, A, B), p) :: tail => run (branch x A B p X) tail

private theorem trace_run_smul (l : List (Gate a b × Fin 2))
    (h : ∀ u ∈ l, u.1.2.1.IsHermitian ∧ u.1.2.1 * u.1.2.1 = 1 ∧
      u.1.2.2.IsHermitian ∧ u.1.2.2 * u.1.2.2 = 1)
    (c : ℂ) (τ : State (r × (a × b))) :
    (run (c • τ.matrix) l).trace = c / 2 ^ l.length := by
  induction l generalizing c τ with
  | nil => simp [run, Matrix.trace_smul, τ.trace_eq_one]
  | cons u l ih =>
    obtain ⟨⟨x, A, B⟩, p⟩ := u
    obtain ⟨hA, hA2, hB, hB2⟩ := h _ List.mem_cons_self
    obtain ⟨σ, he⟩ := branch_smul_state x A B hA hA2 hB hB2 p c τ
    rw [run, he, ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv)), List.length_cons,
      ← div_mul_eq_div_div, pow_succ']

/-- Every fixed transcript of j ideal attempts has weight 2⁻ʲ, independently
of the input, its reference and all rotations selected along that path. -/
theorem trace_run (l : List (Gate a b × Fin 2))
    (h : ∀ u ∈ l, u.1.2.1.IsHermitian ∧ u.1.2.1 * u.1.2.1 = 1 ∧
      u.1.2.2.IsHermitian ∧ u.1.2.2 * u.1.2.2 = 1)
    (τ : State (r × (a × b))) :
    (run τ.matrix l).trace = ((2 : ℂ) ^ l.length)⁻¹ := by
  simpa only [one_smul, one_div] using trace_run_smul l h 1 τ

/-- The probability of reaching doubling j after j wrong parities.
For the physical loop this prefix is used while the weak stages are available. -/
theorem trace_wrong_prefix (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (j : ℕ) (τ : State (r × (a × b))) :
    (run τ.matrix ((List.range j).map fun i ↦ ((correctionAngle i x, A, B), 1))).trace.re =
      ((2 : ℝ) ^ j)⁻¹ := by
  rw [trace_run]
  · simp [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  · intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact ⟨hA, hA2, hB, hB2⟩

end
end Decoupling.LOCC.SignTranscript

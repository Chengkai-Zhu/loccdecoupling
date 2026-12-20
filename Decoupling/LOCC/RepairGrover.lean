import Decoupling.LOCC.RepairGroverBlock

/-!
# Exact block search and a clean promise-OR phase

The query count is witnessed by a circuit derivation with set-independent
local unitaries and calls to the phase oracle. The detection phase is plus
one on the empty set and minus one at the prescribed nonzero cardinality.
No promise is needed for unitarity or for the count.
-/

open QIT Matrix

namespace Decoupling.LOCC.RepairGrover
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A fixed sequence of local gates and n uses of the phase oracle. -/
inductive Uses : ℕ → (Finset α → CMatrix (Option α)) → Prop where
  | localGate (U : CMatrix (Option α)) (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
      Uses 0 (fun _ ↦ U)
  | query : Uses 1 oracle
  | product {m n : ℕ} {F G : Finset α → CMatrix (Option α)}
      (hf : Uses m F) (hg : Uses n G) : Uses (m+n) (fun S ↦ F S * G S)

variable {m n t : ℕ} {F : Finset α → CMatrix (Option α)}

theorem Uses.unitary (h : Uses m F) (S : Finset α) : F S ∈ Matrix.unitaryGroup _ ℂ := by
  induction h with
  | localGate _ hu => exact hu
  | query => exact oracle_unitary S
  | product _ _ ih₁ ih₂ => exact mul_mem ih₁ ih₂

theorem Uses.reverse (h : Uses m F) : Uses m (fun S ↦ (F S)ᴴ) := by
  induction h with
  | localGate U hu =>
    apply Uses.localGate
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  | query => simpa only [oracle_adjoint] using (Uses.query (α := α))
  | @product m n F G _ _ ih₁ ih₂ =>
    simpa only [Nat.add_comm n m, Matrix.conjTranspose_mul] using ih₂.product ih₁

theorem Uses.repeat (h : Uses 1 F) (n : ℕ) : Uses n (fun S ↦ F S ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Uses.localGate (α := α) 1 (one_mem _)
  | succ n ih => simpa only [pow_succ] using ih.product h

variable (ht : 0 < t) (hB : t ≤ Fintype.card α)

/-- The tuned Grover circuit, ending before verification. -/
def search (ht : 0 < t) (hB : t ≤ Fintype.card α) (S : Finset α) : CMatrix (Option α) :=
  (diffusion (initial α t ht hB) * oracle S) ^ iterations (Fintype.card α) t

/-- Compute, verify by a phase, then uncompute. -/
def detect (ht : 0 < t) (hB : t ≤ Fintype.card α) (S : Finset α) : CMatrix (Option α) :=
  (search ht hB S)ᴴ * oracle S * search ht hB S

theorem search_uses : Uses (iterations (Fintype.card α) t) (search ht hB) := by
  exact ((Uses.localGate _ (diffusion_unitary (initial α t ht hB))).product
    Uses.query).repeat _

theorem detect_uses : Uses (phaseCost (Fintype.card α) t) (detect ht hB) := by
  have h := search_uses ht hB
  unfold phaseCost
  rw [two_mul, Nat.add_right_comm]
  exact (h.reverse.product Uses.query).product h

theorem search_unitary (S : Finset α) : search ht hB S ∈ Matrix.unitaryGroup _ ℂ :=
  (search_uses ht hB).unitary S

theorem detect_unitary (S : Finset α) : detect ht hB S ∈ Matrix.unitaryGroup _ ℂ :=
  (detect_uses ht hB).unitary S

theorem detect_adjoint (S : Finset α) : (detect ht hB S)ᴴ = detect ht hB S := by
  rw [detect, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, oracle_adjoint, Matrix.mul_assoc]

theorem search_exact (S : Finset α) (hs : S.card = t) :
    search ht hB S *ᵥ (initial α t ht hB).amp = markedAmp S t :=
  amplification _ _ _ _ (initial_overlap S ht hB hs) (oracle_marked _ _)
    (oracle_initial S ht hB) _ (angle_exact _ _) (angle_cos_ne ht hB)

theorem search_singleton (hb : 1 ≤ Fintype.card α) (i : α) :
    search (by decide : 0 < 1) hb {i} *ᵥ (initial α 1 (by decide) hb).amp =
      Pi.single (some i) 1 := by
  rw [search_exact _ _ _ (Finset.card_singleton _)]
  funext j
  cases j <;> simp [markedAmp,Pi.single_apply]

theorem search_empty :
    search ht hB ∅ *ᵥ (initial α t ht hB).amp = (initial α t ht hB).amp := by
  rw [search, oracle_empty, Matrix.mul_one]
  generalize iterations (Fintype.card α) t = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, diffusion_fixes]

/-- With no faults, even an incorrect positive guess acts as the identity
on the entire query register. -/
theorem detect_empty : detect ht hB ∅ = 1 := by
  rw [detect, oracle_empty, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff'.mp (search_unitary ht hB ∅)

/-- At the guessed cardinality the phase is exact and the query workspace
is returned unchanged. -/
theorem detect_exact (S : Finset α) (hs : S.card = t) :
    detect ht hB S *ᵥ (initial α t ht hB).amp = -(initial α t ht hB).amp := by
  have hu : (search ht hB S)ᴴ * search ht hB S = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (search_unitary ht hB S)
  rw [detect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, search_exact ht hB S hs,
    oracle_marked, ← search_exact ht hB S hs, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hu,
    Matrix.one_mulVec]

/-- A coherent OR phase under the empty-or-t promise. -/
theorem detect_promise (S : Finset α) (hs : S = ∅ ∨ S.card = t) :
    detect ht hB S *ᵥ (initial α t ht hB).amp =
      (if S = ∅ then (1 : ℂ) else -1) • (initial α t ht hB).amp := by
  by_cases h : S = ∅
  · simp [h, detect_empty]
  rw [ite_eq_right h, neg_one_smul]
  exact detect_exact ht hB S (hs.resolve_left h)

end
end Decoupling.LOCC.RepairGrover

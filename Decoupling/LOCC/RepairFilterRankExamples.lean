import Decoupling.LOCC.RepairFilterRank
import Decoupling.LOCC.SupportRepair

open QIT Decoupling.LOCC
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- A common block length works for the support projections of all targets. -/
example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (hL : 0 < L) :
    ∃ B e : ℕ, L ≤ B ∧ e * L ≤ B ∧ ∀ σ : State (a × b),
      ∃ R : CMatrix (TensorPower a B × TensorPower b B), 0 ≤ R ∧ R ≤ 1 ∧
        ‖RepairRankCut.tensor (fun _ : Fin B => repairSupport σ) - R‖ ≤ δ ∧
        OpRankLE R (2^e) := by
  obtain ⟨B, e, hB, he, hf⟩ := exists_repairFilter_rank a b hδ L hL
  exact ⟨B, e, hB, he, fun σ =>
    hf _ (repairSupport_pos σ).isHermitian (repairSupport_idem σ)⟩

#print axioms Decoupling.LOCC.exists_repairFilter_rank

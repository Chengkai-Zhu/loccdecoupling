import Decoupling.LOCC.ReliabilityConvexMix

open QIT Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ω : State (a × b)) (σ : State (c × d)) {k : ℕ} {ε : ℝ}
    (h : ConversionStep k ε ω σ) : ConversionStep k ε ω σ := by
  simpa using ConversionStep.mix ω (fun _ : Unit ↦ 1) (by simp) (by simp)
    (fun _ ↦ σ) (fun _ ↦ ε) σ (by simp) (fun _ ↦ h)

#print axioms Decoupling.LOCC.BellRealizable.mix
#print axioms Decoupling.LOCC.ConversionStep.mix

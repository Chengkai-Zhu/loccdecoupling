import Decoupling.LOCC.ReliabilityLiftNormalize

open QIT Decoupling.Information
namespace Decoupling.LOCC

variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r]

example (ρ : State (a × b)) (Φ : PureVector (r × (a × b))) (h : Φ.Purifies ρ)
    (v : r × (a × b) → ℂ) (D : ℕ) (hr : ∀ i, schmidtRank (fun x ↦ v (i,x)) ≤ D)
    (hd : ampNorm (Φ.amp - v) < 1) :
    ∃ τ : State (a × b), schmidtNumber τ ≤ D ∧
      traceNorm (τ.matrix - ρ.matrix) ≤ 2 * ampNorm (Φ.amp - v) := by
  exact reliabilityLiftNormalize_two ρ Φ.amp v D _ h (by
    rw [ampNorm, ampNormSq_eq_rankOneMatrix_trace_re, Φ.trace_rankOne_eq_one,
      Complex.one_re, Real.sqrt_one]) le_rfl hd hr

#print axioms reliabilityLift_ray
#print axioms reliabilityLiftNormalize_two
#print axioms reliabilityLiftNormalize

end Decoupling.LOCC

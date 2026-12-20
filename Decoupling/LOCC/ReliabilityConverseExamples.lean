import Decoupling.LOCC.ReliabilityConverse

/-!
Regression checks for the conditional reliability-converse assembly.

The exported converse theorems retain their explicit external hypotheses. These
checks do not discharge those hypotheses or claim an unconditional paper
Theorem `sm:thm:converse`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT Matrix

namespace Decoupling.LOCC

#check flagBlocks
#check flaggedExtension
#check componentScale
#check binaryEntropyBits
#check winterX
#check winterY
#check winterBound
#check mixState
#check reliabilityCost
#check oneBitExtensionError
#check OneBitProtocolAdmissible
#check flaggedExtension_marginalB
#check extensionError_flaggedExtension
#check traceNorm_map_sub_le_of_flagged
#check traceNorm_effectiveChannel_sub_state_le
#check exists_prescribedComponent_sequence_bipartite
#check tendsto_scaled_of_errExponent
#check tendsto_winterBound_div
#check cost_accounting_liminf
#check reliabilityConverse_strict
#check reliabilityConverse
#check reliabilityRate_ge_reliabilityCost
#check reliabilityCost_zero
#check reliabilityCost_eq_of_minimizer
#check reliabilityRate_ge_of_minimizer
#check reliabilityConverse_oneBit

example : binaryEntropyBits 0 = 0 := binaryEntropyBits_zero

example (d n : ℕ) : winterBound d n 0 = 0 := by
  simp [winterBound, winterY]

example (n : ℕ) (a : ℝ) :
    (componentScale n a)⁻¹ = (2 : ℝ) ^ ((n : ℝ) * a) :=
  componentScale_inv n a

example {X : Type} [Fintype X] [DecidableEq X] (σ : State X)
    (c : ℝ) (T : CMatrix X) (hc : 0 ≤ c) (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    (flaggedExtension σ c T hc hT hle).marginalB = σ :=
  flaggedExtension_marginalB σ c T hc hT hle

end Decoupling.LOCC

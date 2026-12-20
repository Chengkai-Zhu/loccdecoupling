import Decoupling.Achievability.FiniteSampling

open Decoupling.Achievability Decoupling.Achievability.FiniteSampling

example {r n : ℕ} (D : Mat r) (C : PolarControl r) :
    ∃ f, Represents C (regVec r n D) f := by
  choose f hf using fun i ↦ represents_F D C (bF r n D i)
  exact ⟨_, represents_packet D C hf⟩

#print axioms sample
#print axioms Represents
#print axioms represents_E
#print axioms represents_F
#print axioms represents_sum
#print axioms represents_packet
#print axioms interpolation
#print axioms exists_sampling

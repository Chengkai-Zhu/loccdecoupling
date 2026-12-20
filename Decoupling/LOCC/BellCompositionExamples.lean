import Decoupling.LOCC.BellComposition

open QIT
namespace Decoupling.LOCC

example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel (a × b) (c × d)) (Ψ : Channel (c × d) (a × b))
    (hΦ : BellRealizable 2 Φ) (hΨ : BellRealizable 3 Ψ) :
    ∃ P : MultiRoundLOCC (a × BellHalf 6) (b × BellHalf 6) a b,
      P.maxBellCost ≤ 6 ∧ effectiveChannel 6 P = Ψ.comp Φ :=
  (hΦ.thenChannel hΨ).protocol (by decide)

#print axioms BellRealizable.of_tree
#print axioms BellRealizable.localChannels
#print axioms BellRealizable.effective
#print axioms BellRealizable.thenChannel
#print axioms BellRealizable.protocol

end Decoupling.LOCC

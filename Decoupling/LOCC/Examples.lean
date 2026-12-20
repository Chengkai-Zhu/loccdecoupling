import Decoupling.LOCC.Core

open scoped BigOperators

open QIT

namespace Decoupling.LOCC

noncomputable section

example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) :
    (terminal Φ Ψ).realization = Φ.prod Ψ := by
  rfl

example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) :
    (terminal Φ Ψ).maxBellCost = 0 := by
  rfl

example {a b c d outcome : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) :
    (ofOneWay L).realization.map = L.toChannel.map := by
  exact ofOneWay_realization_map L

example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (t : P.Transcript) :
    t.bellCost ≤ P.maxBellCost := by
  exact transcriptBellCost_le_maxBellCost t

/-- A genuinely two-round Alice/Bob protocol has pathwise cost `1 + 2`. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Channel a a) (Ψ : Channel b b) :
    let P : MultiRoundLOCC a b a b :=
      .alice (FiniteInstrument.ofChannel Φ) (fun _ => 1)
        (fun _ => .bob (FiniteInstrument.ofChannel Ψ) (fun _ => 2)
          (fun _ => .terminal (Channel.idChannel a) (Channel.idChannel b)))
    P.maxBellCost = 3 := by
  simp [maxBellCost]

/-- The corresponding explicit classical transcript also has cost three. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Channel a a) (Ψ : Channel b b) :
    let P : MultiRoundLOCC a b a b :=
      .alice (FiniteInstrument.ofChannel Φ) (fun _ => 1)
        (fun _ => .bob (FiniteInstrument.ofChannel Ψ) (fun _ => 2)
          (fun _ => .terminal (Channel.idChannel a) (Channel.idChannel b)))
    let t : P.Transcript :=
      .alice _ _ _ Unit.unit (.bob _ _ _ Unit.unit (.terminal _ _))
    t.bellCost = 3 := by
  rfl

end

end Decoupling.LOCC

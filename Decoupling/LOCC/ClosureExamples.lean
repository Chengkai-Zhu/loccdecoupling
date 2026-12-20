import Decoupling.LOCC.Core

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example {a₀ a b c d : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a₀ a) (P : MultiRoundLOCC a b c d) :
    (P.prependAlice Φ).realization.map =
      P.realization.map.comp (Φ.prod (Channel.idChannel b)).map := by
  exact MultiRoundLOCC.prependAlice_realization_map Φ P

example {a b₀ b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b₀] [DecidableEq b₀] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : Channel b₀ b) (P : MultiRoundLOCC a b c d) :
    (P.prependBob Ψ).realization.map =
      P.realization.map.comp ((Channel.idChannel a).prod Ψ).map := by
  exact MultiRoundLOCC.prependBob_realization_map Ψ P

example {a₀ a b c d : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a₀ a) (P : MultiRoundLOCC a b c d) :
    (P.prependAlice Φ).maxBellCost = P.maxBellCost := by
  exact MultiRoundLOCC.prependAlice_maxBellCost Φ P

example {a b₀ b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b₀] [DecidableEq b₀] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : Channel b₀ b) (P : MultiRoundLOCC a b c d) :
    (P.prependBob Ψ).maxBellCost = P.maxBellCost := by
  exact MultiRoundLOCC.prependBob_maxBellCost Ψ P

example {a b c c' d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (Φ : Channel c c') (P : MultiRoundLOCC a b c d) :
    (P.postprocessAlice Φ).realization.map =
      (Φ.prod (Channel.idChannel d)).map.comp P.realization.map := by
  exact MultiRoundLOCC.postprocessAlice_realization_map Φ P

example {a b c d d' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Ψ : Channel d d') (P : MultiRoundLOCC a b c d) :
    (P.postprocessBob Ψ).realization.map =
      ((Channel.idChannel c).prod Ψ).map.comp P.realization.map := by
  exact MultiRoundLOCC.postprocessBob_realization_map Ψ P

example {a b c c' d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (Φ : Channel c c') (P : MultiRoundLOCC a b c d) :
    (P.postprocessAlice Φ).maxBellCost = P.maxBellCost := by
  exact MultiRoundLOCC.postprocessAlice_maxBellCost Φ P

example {a b c d d' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Ψ : Channel d d') (P : MultiRoundLOCC a b c d) :
    (P.postprocessBob Ψ).maxBellCost = P.maxBellCost := by
  exact MultiRoundLOCC.postprocessBob_maxBellCost Ψ P

end

end Decoupling.LOCC

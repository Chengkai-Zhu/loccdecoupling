import Decoupling.LOCC.Purification

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example {x r : Type} [Fintype x] [DecidableEq x] [Fintype r] [DecidableEq r]
    (R : Channel x x) (ρ : State x) (τ : State (Prod r x))
    (hτ : τ.marginalB = ρ) :
    extensionError R ρ τ ≤ canonicalPurificationError R ρ := by
  exact extensionError_le_canonicalPurificationError R ρ τ hτ

example {x : Type} [Fintype x] [DecidableEq x]
    (R : Channel x x) (ρ : State x) :
    IsGreatest (extensionErrorSet R ρ) (canonicalPurificationError R ρ) := by
  exact isGreatest_extensionErrorSet R ρ

example {x : Type} [Fintype x] [DecidableEq x]
    (R : Channel x x) (ρ : State x) :
    sSup (extensionErrorSet R ρ) = canonicalPurificationError R ρ := by
  exact sSup_extensionErrorSet R ρ

example {x r : Type} [Fintype x] [DecidableEq x] [Fintype r] [DecidableEq r]
    (R : Channel x x) (ρ : State x) (Ψ : PureVector (Prod r x))
    (hΨ : Ψ.Purifies ρ) :
    extensionError R ρ Ψ.state = canonicalPurificationError R ρ := by
  exact extensionError_eq_canonicalPurificationError_of_purifies R ρ Ψ hΨ

end

end Decoupling.LOCC

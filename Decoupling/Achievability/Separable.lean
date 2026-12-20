import Decoupling.Achievability.ExactCases
import Decoupling.LOCC.ReliabilitySeparable

/-! # Separable targets -/

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

/-- Specialization of the exact zero-budget protocol to the QIT definition
of separability. No restriction on the rank of the target is needed. -/
theorem eqFree_separable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) (hs : QIT.IsSeparable.{0, 0, 0} ρ) : eqFree ρ :=
  eqFree_of_schmidtNumber_le_one ρ (reliabilitySeparable_schmidtNumber hs).le

end Decoupling.Achievability

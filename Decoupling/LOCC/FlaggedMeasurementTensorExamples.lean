import Decoupling.LOCC.FlaggedMeasurementTensor

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

example (x a y b : Type) [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    [Fintype y] [DecidableEq y] [Fintype b] [DecidableEq b]
    (M : POVM x a) (N : POVM y b) (ρ : State a) (τ : State b) (u : x) (v : y) :
    ((povmProd M N).prob (ρ.prod τ) (u, v) : ℝ) =
      (M.prob ρ u : ℝ) * (N.prob τ v : ℝ) := by
  exact povmProd_prob_prod M N ρ τ u v

example (x a : Type) [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    (M : POVM x a) (ρ : State a) (n : ℕ) (y : TensorPower x n) :
    ((povmTensorPower M n).prob (ρ.tensorPower n) y : ℝ) =
      ∏ i : Fin n, (M.prob ρ (tensorPowerEquiv n y i) : ℝ) := by
  exact povmTensorPower_prob_tensorPower M ρ n y

example (p : unitInterval) (n : ℕ) (y : TensorPower (Fin 2 × Fin 2) n) :
    ((flaggedStringPOVM n).prob ((flaggedQutritState p).tensorPower n) y : ℝ) =
      ∏ i : Fin n,
        (if tensorPowerEquiv n y i = (1, 1) then (p : ℝ)
         else if tensorPowerEquiv n y i = (0, 0) then 1 - (p : ℝ) else 0) := by
  exact flaggedStringPOVM_prob p n y

example (p : unitInterval) (y : TensorPower (Fin 2 × Fin 2) 0) :
    ((flaggedStringPOVM 0).prob ((flaggedQutritState p).tensorPower 0) y : ℝ) = 1 := by
  rw [flaggedStringPOVM_prob]
  simp

end

end Decoupling.LOCC

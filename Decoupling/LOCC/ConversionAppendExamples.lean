import Decoupling.LOCC.ConversionAppend

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) {n m : ℕ}
    (Ω : State ((TensorPower a n × TensorPower a m) × (TensorPower b n × TensorPower b m))) :
    marginalError σ (Ω.reindex ((TensorPower.takeDropEquiv a n m).symm.prodCongr
      (TensorPower.takeDropEquiv b n m).symm)) ≤
    max (marginalError σ (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalA)
      (marginalError σ (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalB) :=
  marginalError_append_le σ Ω
    ((marginalError_nonneg _ _).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)

#print axioms pairMarginal_append_left
#print axioms pairMarginal_append_right
#print axioms marginalError_append_le

end Decoupling.LOCC

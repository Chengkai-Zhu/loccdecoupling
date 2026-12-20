import Decoupling.LOCC.SignCorrectionStage

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

#check weakPairPreparation_maxBellCost
#check weakPairPreparation_realization
#check oneSignStageProtocol_maxBellCost
#check oneSignStageTranscriptMap_eq_stageInstrument_branch
#check oneSignStageTranscriptMap_apply_stageKraus
#check oneSignStageProtocol_realization_map
#check oneSignStageProtocol_realization_map_eq_stageInstrument_total
#check stageBranch_action_with_reference
#check stageBranch_probability
#check stageBranch_parity_probability
#check rotationGate_mul_rotationGate
#check rotationGate_signCorrection_success
#check rotationGate_signCorrection_failure

example : (weakPairPreparation 0 (by norm_num)).maxBellCost = 0 :=
  weakPairPreparation_maxBellCost 0 (by norm_num)

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (oneSignStageProtocol A B hA hA2 hB hB2).realization.map =
      (stageInstrument A B hA hA2 hB hB2).total.map :=
  oneSignStageProtocol_realization_map_eq_stageInstrument_total A B hA hA2 hB hB2

example {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (m n : Fin 2)
    (τ : State (r × (a × b))) :
    (referenceStageKraus A B m n * Matrix.kronecker τ.matrix (weakPair x).state.matrix *
      (referenceStageKraus A B m n)ᴴ).trace = 1 / 4 :=
  stageBranch_probability x A B hA hA2 hB hB2 m n τ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    rotationGate (accumulatedAngle j x) A B * rotationGate (correctionAngle j x) A B =
      rotationGate x A B ∧
    rotationGate (accumulatedAngle j x) A B * rotationGate (-correctionAngle j x) A B =
      rotationGate (accumulatedAngle (j + 1) x) A B :=
  rotationGate_signCorrection_failure j x A B hA2 hB2

end Decoupling.LOCC

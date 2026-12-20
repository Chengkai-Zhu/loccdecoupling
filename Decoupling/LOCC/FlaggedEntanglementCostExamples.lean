import Decoupling.LOCC.FlaggedEntanglementCost

/-! # Regression suite for `Decoupling.LOCC.FlaggedEntanglementCost` -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-- See `zeroFlags_bellFlagCount`. -/
example (n : ℕ) : bellFlagCount (zeroFlags n) = 0 :=
  zeroFlags_bellFlagCount n

/-- See `routing_zero_Tin`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    (flagRouting n b (zeroFlags n) y).Tin = ∅ :=
  routing_zero_Tin n b y

/-- See `routing_zero_S_eq_activePositions`. -/
example (n b : ℕ) (y : Fin n → Fin 2) (hy : bellFlagCount y ≤ b) :
    (flagRouting n b (zeroFlags n) y).S = activePositions y :=
  routing_zero_S_eq_activePositions n b y hy

/-- See `sectorPureAmp_activePositions`. -/
example (n : ℕ) (y z : Fin n → Fin 2) (p : QutritString n × QutritString n) :
    sectorPureAmp y z (activePositions y) (labelEquiv n p) = flaggedPureAmp n y p :=
  sectorPureAmp_activePositions n y z p

/-- See `star_allTwoAmp`. -/
example (n : ℕ) (s : QutritString n) : star (allTwoAmp n s) = allTwoAmp n s :=
  star_allTwoAmp n s

/-- See `qutritBasisState_trace`. -/
example (n : ℕ) : (qutritBasisState n).matrix.trace = 1 :=
  qutritBasisState_trace n

/-- See `stringFlags_eq_zeroFlags_iff`. -/
example (n : ℕ) (s : QutritString n) :
    stringFlags s = zeroFlags n ↔ s = allTwoString n :=
  stringFlags_eq_zeroFlags_iff n s

/-- See `flaggedPureAmp_zeroFlags_eq`. -/
example (n : ℕ) (sA sB : QutritString n) :
    flaggedPureAmp n (zeroFlags n) (sA, sB) = allTwoAmp n sA * allTwoAmp n sB :=
  flaggedPureAmp_zeroFlags_eq n sA sB

/-- See `leafOutA_zero_eq_routeOut`. -/
example (n b : ℕ) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) :
    leafOutA (flagRouting n b (zeroFlags n) y).e y z a = routeOut n b y z a.2 :=
  leafOutA_zero_eq_routeOut n b y z a

/-- See `leafOutB_zero_eq_routeOut`. -/
example (n b : ℕ) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) :
    leafOutB (flagRouting n b (zeroFlags n) y).e y z a = routeOut n b y z a.2 :=
  leafOutB_zero_eq_routeOut n b y z a

/-- See `kron_leaf_zero_flagged`. -/
example (n b : ℕ) (y z : Fin n → Fin 2) :
    MatrixMap.kron (flagLeafA n b (zeroFlags n) y z).map
      (flagLeafB n b (zeroFlags n) y z).map
      (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b)) =
    rankOneMatrix (fun p : QutritString n × QutritString n =>
      sectorPureAmp y z (flagRouting n b (zeroFlags n) y).S (labelEquiv n p)) :=
  kron_leaf_zero_flagged n b y z

/-- See `flaggedPreparationBranchOutput_eq_sector`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    flaggedPreparationBranchOutput n b y =
      rankOneMatrix (fun p : QutritString n × QutritString n =>
        sectorPureAmp y (zeroFlags n) (flagRouting n b (zeroFlags n) y).S
          (labelEquiv n p)) :=
  flaggedPreparationBranchOutput_eq_sector n b y

/-- See `flaggedPreparationBranchOutput_eq_target_of_card_le`. -/
example (n b : ℕ) (y : Fin n → Fin 2) (hy : bellFlagCount y ≤ b) :
    flaggedPreparationBranchOutput n b y = (flaggedPureVector n y).state.matrix :=
  flaggedPreparationBranchOutput_eq_target_of_card_le n b y hy

/-- See `flaggedPreparationBranchOutput_posSemidef`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    (flaggedPreparationBranchOutput n b y).PosSemidef :=
  flaggedPreparationBranchOutput_posSemidef n b y

/-- See `flaggedPreparationBranchOutput_trace`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    (flaggedPreparationBranchOutput n b y).trace = 1 :=
  flaggedPreparationBranchOutput_trace n b y

/-- See `traceNorm_flaggedPreparationBranchOutput`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    traceNorm (flaggedPreparationBranchOutput n b y) = 1 :=
  traceNorm_flaggedPreparationBranchOutput n b y

/-- See `traceNorm_flaggedPreparationBranchOutput_sub_target_le_two`. -/
example (n b : ℕ) (y : Fin n → Fin 2) :
    traceNorm (flaggedPreparationBranchOutput n b y -
      (flaggedPureVector n y).state.matrix) ≤ 2 :=
  traceNorm_flaggedPreparationBranchOutput_sub_target_le_two n b y

/-- See `flaggedWeight_le_one`. -/
example (p : unitInterval) (n : ℕ) (y : Fin n → Fin 2) :
    flaggedWeight p y ≤ 1 :=
  flaggedWeight_le_one p y

/-- See `flaggedPreparationProtocol_realization_apply`. -/
example (n b : ℕ) (p : unitInterval)
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)))) :
    (flaggedPreparationProtocol n b p).realization.map X =
      ∑ y : Fin n → Fin 2,
        MatrixMap.kron (flagLeafA n b (zeroFlags n) y (zeroFlags n)).map
          (flagLeafB n b (zeroFlags n) y (zeroFlags n)).map
          (MatrixMap.kron (flaggedSampleBranch (n := n) (b := b) p y)
            (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map X) :=
  flaggedPreparationProtocol_realization_apply n b p X

/-- See `effectiveChannel_flaggedPreparationProtocol_applyState_matrix`. -/
example (n b : ℕ) (p : unitInterval)
    (σ : State (Prod (QutritString n) (QutritString n))) :
    ((effectiveChannel b (flaggedPreparationProtocol n b p)).applyState σ).matrix =
      flaggedPreparedMatrix n b p :=
  effectiveChannel_flaggedPreparationProtocol_applyState_matrix n b p σ

/-- See `preparationError_flaggedPreparationProtocol_eq_traceNorm`. -/
example (n b : ℕ) (p : unitInterval) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) =
    traceNorm (flaggedPreparedMatrix n b p -
      ((flaggedQutritState p).tensorPowerBipartite n).matrix) :=
  preparationError_flaggedPreparationProtocol_eq_traceNorm n b p

/-- See `flaggedTailWeight_nonneg`. -/
example (p : unitInterval) (n b : ℕ) : 0 ≤ flaggedTailWeight p n b :=
  flaggedTailWeight_nonneg p n b

/-- See `preparationError_flaggedPreparationProtocol_le_two_tail`. -/
example (n b : ℕ) (p : unitInterval) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) ≤
      2 * flaggedTailWeight p n b :=
  preparationError_flaggedPreparationProtocol_le_two_tail n b p

/-- See `flaggedTailWeight_eq_zero_of_budget_ge_n`. -/
example (p : unitInterval) (n b : ℕ) (hb : n ≤ b) :
    flaggedTailWeight p n b = 0 :=
  flaggedTailWeight_eq_zero_of_budget_ge_n p n b hb

/-- See `preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n`. -/
example (p : unitInterval) (n b : ℕ) (hb : n ≤ b) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) = 0 :=
  preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n p n b hb

/-- See `bellFlagCount_eq_sum_flaggedBit`. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    (bellFlagCount x : ℝ) = ∑ t : Fin n, flaggedBit x t :=
  bellFlagCount_eq_sum_flaggedBit x

/-- See `sum_flaggedWeight_mul_prod_bit`. -/
example (p : unitInterval) (n : ℕ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x *
      (∏ i ∈ S, if x i = 1 then (1 : ℝ) else 0)) =
      (p : ℝ) ^ S.card :=
  sum_flaggedWeight_mul_prod_bit p n S

/-- See `sum_flaggedWeight_mul_count`. -/
example (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ)) =
      (n : ℝ) * (p : ℝ) :=
  sum_flaggedWeight_mul_count p n

/-- See `sum_flaggedWeight_mul_count_sq`. -/
example (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ) ^ 2) =
      (n : ℝ) * (p : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 :=
  sum_flaggedWeight_mul_count_sq p n

/-- See `sum_flaggedWeight_variance`. -/
example (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2,
      flaggedWeight p x * ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) :=
  sum_flaggedWeight_variance p n

/-- See `flaggedTailWeight_le_chebyshev`. -/
example (p : unitInterval) (n b : ℕ)
    (hb : (n : ℝ) * (p : ℝ) ≤ (b : ℝ)) :
    flaggedTailWeight p n b ≤
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) /
        (((b : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) :=
  flaggedTailWeight_le_chebyshev p n b hb

/-- See `flaggedBudgetPad_nonneg`. -/
example (n : ℕ) : 0 ≤ flaggedBudgetPad n :=
  flaggedBudgetPad_nonneg n

/-- See `le_flaggedPreparationBudget`. -/
example (p : unitInterval) (n : ℕ) :
    (n : ℝ) * (p : ℝ) ≤ (flaggedPreparationBudget p n : ℝ) :=
  le_flaggedPreparationBudget p n

/-- See `flaggedPreparationBudget_lt_upper`. -/
example (p : unitInterval) (n : ℕ) :
    (flaggedPreparationBudget p n : ℝ) <
      (n : ℝ) * (p : ℝ) + flaggedBudgetPad n + 1 :=
  flaggedPreparationBudget_lt_upper p n

/-- See `flaggedBudgetPad_sq`. -/
example (n : ℕ) :
    (flaggedBudgetPad n) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) :=
  flaggedBudgetPad_sq n

/-- See `tendsto_flaggedBudgetPad_div_nat`. -/
example :
    Tendsto (fun n : ℕ => flaggedBudgetPad n / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_flaggedBudgetPad_div_nat

/-- See `tendsto_flaggedBudgetPad_add_one_div_nat`. -/
example :
    Tendsto (fun n : ℕ => (flaggedBudgetPad n + 1) / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_flaggedBudgetPad_add_one_div_nat

/-- See `tendsto_flaggedTailWeight`. -/
example (p : unitInterval) :
    Tendsto (fun n : ℕ => flaggedTailWeight p n (flaggedPreparationBudget p n))
      atTop (𝓝 0) :=
  tendsto_flaggedTailWeight p

/-- See `flaggedPreparationBudget_eventually_le`. -/
example (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (flaggedPreparationBudget p n : ℝ) ≤ ((p : ℝ) + ε) * (n : ℝ) :=
  flaggedPreparationBudget_eventually_le p hε

/-- See `entanglementCost_flaggedQutritState_le`. -/
example (p : unitInterval) :
    entanglementCost (flaggedQutritState p) ≤ ENNReal.ofReal (p : ℝ) :=
  entanglementCost_flaggedQutritState_le p

/-- See `entanglementCost_flaggedQutritState_zero`. -/
example : entanglementCost (flaggedQutritState 0) = 0 :=
  entanglementCost_flaggedQutritState_zero

/-- See `entanglementCost_flaggedQutritState_one_le`. -/
example : entanglementCost (flaggedQutritState 1) ≤ 1 :=
  entanglementCost_flaggedQutritState_one_le

/-- Concrete finite regression: one copy at `p = 1/2` with one Bell pair is
prepared exactly, because the budget `b = 1` is at least `n = 1`. -/
example :
    preparationError 1
      (flaggedPreparationProtocol 1 1 ⟨1 / 2, by norm_num, by norm_num⟩)
      ((flaggedQutritState ⟨1 / 2, by norm_num, by norm_num⟩).tensorPowerBipartite 1) = 0 :=
  preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n
    ⟨1 / 2, by norm_num, by norm_num⟩ 1 1 le_rfl

/-- Concrete finite regression: at `p = 1` one copy with one Bell pair is
prepared exactly. -/
example :
    preparationError 1
      (flaggedPreparationProtocol 1 1 1)
      ((flaggedQutritState 1).tensorPowerBipartite 1) = 0 :=
  preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n 1 1 1 le_rfl

/-- Concrete finite regression: at `p = 0` one copy with one Bell pair is
prepared exactly. -/
example :
    preparationError 1
      (flaggedPreparationProtocol 1 1 0)
      ((flaggedQutritState 0).tensorPowerBipartite 1) = 0 :=
  preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n 0 1 1 le_rfl

/-- Concrete finite regression: for budget `n`, the tail probability is zero at
`n = 2`. -/
example :
    flaggedTailWeight ⟨1 / 2, by norm_num, by norm_num⟩ 2 2 = 0 :=
  flaggedTailWeight_eq_zero_of_budget_ge_n
    ⟨1 / 2, by norm_num, by norm_num⟩ 2 2 le_rfl

end

end Decoupling.LOCC

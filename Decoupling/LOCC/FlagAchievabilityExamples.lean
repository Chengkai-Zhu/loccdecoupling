import Decoupling.LOCC.FlagAchievability

/-! # Regression suite for `Decoupling.LOCC.FlagAchievability`

Every example restates a theorem of the module and closes it by that theorem. -/
open scoped BigOperators ComplexOrder MatrixOrder unitInterval NNReal ProbabilityTheory Topology

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

noncomputable section

/-- See `flagLeafA_map`. -/
example (n b : ℕ) (x y z : Fin n → Fin 2) : (flagLeafA n b x y z).map = MatrixMap.ofKraus (indKraus (leafOutA (flagRouting n b x y).e y z) (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)) :=
  flagLeafA_map n b x y z

/-- See `flagLeafB_map`. -/
example (n b : ℕ) (x y z : Fin n → Fin 2) : (flagLeafB n b x y z).map = MatrixMap.ofKraus (indKraus (leafOutB (flagRouting n b x y).e y z) (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)) :=
  flagLeafB_map n b x y z

/-- See `flagAchievabilityInstrument_branch`. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) : (flagAchievabilityInstrument n b hp0 hp1).branch o = flagBranch (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 :=
  flagAchievabilityInstrument_branch n b hp0 hp1 o

/-- See `flagAchievabilityProtocol_realization_apply`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) → ℂ) : (flagAchievabilityProtocol n b hp0 hp1).realization.map (crossMatrix Ψ Ψ') = ∑ o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2), MatrixMap.kron (flagLeafA n b o.1 o.2.1 o.2.2).map (flagLeafB n b o.1 o.2.1 o.2.2).map (MatrixMap.kron ((flagAchievabilityInstrument n b hp0 hp1).branch o) ((Channel.idChannel (Prod (QutritString n) (BellHalf b))).map) (crossMatrix Ψ Ψ')) :=
  flagAchievabilityProtocol_realization_apply hp0 hp1 Ψ Ψ'

/-- See `flagKrausAmp_flaggedBellAmp`. -/
example {n b : ℕ} (c : ℝ) (x x' : Fin n → Fin 2) (q : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))) : flagKrausAmp c x' (flaggedBellAmp n x b) q = if x' = x then ((Real.sqrt c : ℝ) : ℂ) * flaggedBellAmp n x b q else 0 :=
  flagKrausAmp_flaggedBellAmp c x x' q

/-- See `flagKraus_comm`. -/
example {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2) (s a : Prod (QutritString n) (BellHalf b)) : flagKraus c x s a = flagKraus c x a s :=
  flagKraus_comm c x s a

/-- See `flagKrausAmp_eq`. -/
example {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2) (Ψ : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) → ℂ) (p : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))) : flagKrausAmp c x Ψ p = ∑ a, flagKraus c x a p.1 * Ψ (a, p.2) :=
  flagKrausAmp_eq c x Ψ p

/-- See `crossMatrix_zero_right`. -/
example {α : Type} [Fintype α] [DecidableEq α] (ψ : α → ℂ) : crossMatrix ψ 0 = 0 :=
  crossMatrix_zero_right ψ

/-- See `crossMatrix_smul_self`. -/
example {α : Type} [Fintype α] [DecidableEq α] (r : ℂ) (ψ : α → ℂ) : crossMatrix (r • ψ) (r • ψ) = (r * star r) • crossMatrix ψ ψ :=
  crossMatrix_smul_self r ψ

/-- See `flagAchievabilityProtocol_realization_apply_cross`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) → ℂ) : (flagAchievabilityProtocol n b hp0 hp1).realization.map (crossMatrix Ψ Ψ') = ∑ o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2), MatrixMap.kron (flagLeafA n b o.1 o.2.1 o.2.2).map (flagLeafB n b o.1 o.2.1 o.2.2).map (crossMatrix (flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ) (flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ')) :=
  flagAchievabilityProtocol_realization_apply_cross hp0 hp1 Ψ Ψ'

/-- See `kron_flagLeaf_flagged`. -/
example {n b : ℕ} (x y z : Fin n → Fin 2) : MatrixMap.kron (flagLeafA n b x y z).map (flagLeafB n b x y z).map (rankOneMatrix (flaggedBellAmp n x b)) = rankOneMatrix (flagOutputPure n b x y z) :=
  kron_flagLeaf_flagged x y z

/-- See `zWeight_pos`. -/
example (n : ℕ) : 0 < zWeight n :=
  zWeight_pos n

/-- See `zWeight_nonneg`. -/
example (n : ℕ) : 0 ≤ zWeight n :=
  zWeight_nonneg n

/-- See `flagAchievabilityProtocol_realization_flagged`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Fin 2) : (flagAchievabilityProtocol n b hp0 hp1).realization.map (rankOneMatrix (flaggedBellAmp n x b)) = ∑ y : Fin n → Fin 2, ∑ z : Fin n → Fin 2, (((flagChoiceWeight n b hp0 hp1 x y * zWeight n : ℝ) : ℂ)) • rankOneMatrix (flagOutputPure n b x y z) :=
  flagAchievabilityProtocol_realization_flagged hp0 hp1 x

/-- See `effectiveChannel_flagAchievabilityProtocol_map`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : CMatrix (Prod (QutritString n) (QutritString n))) : (effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).map X = (flagAchievabilityProtocol n b hp0 hp1).realization.map ((appendBellResource (a := QutritString n) (b := QutritString n) b).map X) :=
  effectiveChannel_flagAchievabilityProtocol_map hp0 hp1 X

/-- See `effectiveChannel_flagAchievabilityProtocol_flagCross`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x y : Fin n → Fin 2} (hxy : x ≠ y) : (effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).map (flagCrossMatrix n x y) = 0 :=
  effectiveChannel_flagAchievabilityProtocol_flagCross hp0 hp1 hxy

/-- See `effectiveChannel_flagAchievabilityProtocol_matrix`. -/
example {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Fin 2) : ((effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).applyState (flaggedPureVector n x).state).matrix = (∑ y : Fin n → Fin 2, ((flagChoiceWeight n b hp0 hp1 x y : ℝ) : ℂ) • sectorOutput2 n y (flagRouting n b x y).S).submatrix (labelEquiv n) (labelEquiv n) :=
  effectiveChannel_flagAchievabilityProtocol_matrix hp0 hp1 x

/-- See `traceNorm_effectiveChannel_flagAchievabilityProtocol`. -/
example (p : unitInterval) {n b : ℕ} (x : Fin n → Fin 2) : traceNorm (((effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))).applyState (flaggedPureVector n x).state).matrix - ((flaggedQutritState p).tensorPowerBipartite n).matrix) ≤ 2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain ((bellFlagCountFin x : ℕ)) b k * Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) (unitInterval.nonneg p) (unitInterval.le_one p) k) :=
  traceNorm_effectiveChannel_flagAchievabilityProtocol p x

/-- See `effectiveChannel_flagAchievabilityProtocol_offDiagonal`. -/
example (p : unitInterval) {n b : ℕ} {x y : Fin n → Fin 2} (hxy : x ≠ y) (i i' : QutritString n × QutritString n) : (((Channel.idChannel (Fin n → Fin 2)).prod (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p)))).applyState (flaggedPurification p n).state).matrix (x, i) (y, i') = 0 :=
  effectiveChannel_flagAchievabilityProtocol_offDiagonal p hxy i i'

/-- See `flaggedConditionalError_effectiveChannel_le`. -/
example (p : unitInterval) (n b : ℕ) : flaggedConditionalError p n (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))) ≤ Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  flaggedConditionalError_effectiveChannel_le p n b

/-- See `flagAchievabilityProtocol_protocolError`. -/
example (p : unitInterval) (n b : ℕ) : protocolError b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p)) ((flaggedQutritState p).tensorPowerBipartite n) ≤ Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  flagAchievabilityProtocol_protocolError p n b

/-- See `iidOperationalError_le_flaggedError`. -/
example (p : unitInterval) (n b : ℕ) : iidOperationalError n b (flaggedQutritState p) ≤ Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  iidOperationalError_le_flaggedError p n b

/-- See `iidOperationalError_eq_flaggedError`. -/
example (p : unitInterval) (n b : ℕ) : iidOperationalError n b (flaggedQutritState p) = Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  iidOperationalError_eq_flaggedError p n b

end

end Decoupling.LOCC

import Decoupling.LOCC.FlagBlocks
import Decoupling.LOCC.FlagInstrument
import Decoupling.LOCC.FlagLeaves
import Decoupling.LOCC.FlagRouting
import Decoupling.LOCC.FlagChoice
import Decoupling.LOCC.IndKraus
import Decoupling.LOCC.SectorStates2

/-!
# The achievability protocol for the flagged model

The protocol: Alice reads the flags `x` of her qutrit string, draws the output
flags `y` from the greedy optimizer of the input count and the bit string `z`
uniformly, and broadcasts `(y, z)`. Both parties then apply their leaf: Bell
pairs are routed into `min (|x| + b) |y|` output slots, the other slots with
flag `1` receive `|z_i z_i⟩`, and the slots with flag `0` receive `|22⟩`.

Alice's flag measurement keeps different flag strings from leaking into each
other, so the error on the flagged purification is the average of the errors on
the flagged strings. On each flagged string the output is a mixture of the
two-register sector states, whose trace-norm distance to the target is bounded
in `SectorStates2`. Averaging gives the achievability inequality, which
together with the converse of `FlaggedConverse` identifies the operational
error of the flagged state with the variational expression `flaggedError`.
-/

/-!
# Assembly, part C: the achievability protocol (developed against stubs; the
import of the stub modules is replaced by the real modules at integration)
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The routing used by the protocol for the input flags `x` and the outcome
flags `y`. -/
def flagRouting (n b : ℕ) (x y : Fin n → Fin 2) : Routing n b x y :=
  Classical.choice (exists_Routing n b x y)

/-- Alice's leaf channel for the input flags `x` and the outcome `(y, z)`. -/
def flagLeafA (n b : ℕ) (x y z : Fin n → Fin 2) :
    Channel (Prod (QutritString n) (BellHalf b)) (QutritString n) :=
  indKrausChannel (leafOutA (flagRouting n b x y).e y z)
    (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)
    (injective_leafOutA_leafDump (flagRouting n b x y).e y z
      (injective_routeFA_routeD (flagRouting n b x y).e y z))

/-- Bob's leaf channel for the input flags `x` and the outcome `(y, z)`. -/
def flagLeafB (n b : ℕ) (x y z : Fin n → Fin 2) :
    Channel (Prod (QutritString n) (BellHalf b)) (QutritString n) :=
  indKrausChannel (leafOutB (flagRouting n b x y).e y z)
    (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)
    (injective_leafOutB_leafDump (flagRouting n b x y).e y z
      (injective_routeFB_routeD (flagRouting n b x y).e y z))

/-- The achievability protocol: Alice reads her flags `x`, draws `y` from the
greedy optimizer of the input count and `z` uniformly, broadcasts `(y, z)`, and
both parties route Bell pairs into the slots `S`. -/
def flagAchievabilityProtocol (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MultiRoundLOCC (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))
      (QutritString n) (QutritString n) :=
  .alice (flagChoiceInstrument n b (fun x y => flagChoiceWeight n b hp0 hp1 x y)
      (fun x y => flagChoiceWeight_nonneg n b hp0 hp1 x y)
      (fun x => sum_flagChoiceWeight n b hp0 hp1 x)) (fun _ => 0)
    (fun o => .terminal (flagLeafA n b o.1 o.2.1 o.2.2) (flagLeafB n b o.1 o.2.1 o.2.2))

/-- The leaves as matrix maps. -/
theorem flagLeafA_map (n b : ℕ) (x y z : Fin n → Fin 2) :
    (flagLeafA n b x y z).map =
      MatrixMap.ofKraus (indKraus (leafOutA (flagRouting n b x y).e y z)
        (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)) := rfl

theorem flagLeafB_map (n b : ℕ) (x y z : Fin n → Fin 2) :
    (flagLeafB n b x y z).map =
      MatrixMap.ofKraus (indKraus (leafOutB (flagRouting n b x y).e y z)
        (leafDump (flagRouting n b x y).Tin (flagRouting n b x y).Tres)) := rfl

/-- The instrument of the protocol. -/
def flagAchievabilityInstrument (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteInstrument (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) ((Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) :=
  flagChoiceInstrument n b (fun x y => flagChoiceWeight n b hp0 hp1 x y)
    (fun x y => flagChoiceWeight_nonneg n b hp0 hp1 x y)
    (fun x => sum_flagChoiceWeight n b hp0 hp1 x)

theorem flagAchievabilityInstrument_branch (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (flagAchievabilityInstrument n b hp0 hp1).branch o =
      flagBranch (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 := rfl

/-- The realization of the protocol on an arbitrary cross matrix, in
definitional form. -/
theorem flagAchievabilityProtocol_realization_apply {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b))
        (Prod (QutritString n) (BellHalf b)) → ℂ) :
    (flagAchievabilityProtocol n b hp0 hp1).realization.map (crossMatrix Ψ Ψ') =
      ∑ o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2),
        MatrixMap.kron (flagLeafA n b o.1 o.2.1 o.2.2).map (flagLeafB n b o.1 o.2.1 o.2.2).map
          (MatrixMap.kron ((flagAchievabilityInstrument n b hp0 hp1).branch o)
            ((Channel.idChannel (Prod (QutritString n) (BellHalf b))).map)
            (crossMatrix Ψ Ψ')) := by
  unfold flagAchievabilityProtocol
  simp only [MultiRoundLOCC.realization, instrumentChannel, Channel.prod,
    FiniteInstrument.prodIdRight, LinearMap.comp_apply, LinearMap.sum_apply]
  rfl

/-- The branch amplitude of an outcome with weight `c` and flag string `x`. -/
def flagKrausAmp {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (Ψ : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) → ℂ)
    (q : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))) : ℂ :=
  ∑ a, flagKraus c x q.1 a * Ψ (a, q.2)

/-- On a flagged input, a branch keeps the input only if its flag string agrees. -/
theorem flagKrausAmp_flaggedBellAmp {n b : ℕ} (c : ℝ) (x x' : Fin n → Fin 2)
    (q : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))) :
    flagKrausAmp c x' (flaggedBellAmp n x b) q =
      if x' = x then ((Real.sqrt c : ℝ) : ℂ) * flaggedBellAmp n x b q else 0 := by
  unfold flagKrausAmp
  exact flagKraus_flaggedBellAmp c x x' q.1 q.2

/-- The weighted flag projector is symmetric. -/
theorem flagKraus_comm {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    flagKraus c x s a = flagKraus c x a s := by
  unfold flagKraus
  simp only [Matrix.of_apply]
  by_cases h : s = a
  · subst h
    rfl
  · rw [ite_eq_right (fun hc => h hc.2), ite_eq_right (fun hc => h hc.2.symm), mul_zero]

theorem flagKrausAmp_eq {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (Ψ : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) → ℂ)
    (p : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))) :
    flagKrausAmp c x Ψ p = ∑ a, flagKraus c x a p.1 * Ψ (a, p.2) := by
  unfold flagKrausAmp
  apply Finset.sum_congr rfl
  intro a _
  rw [flagKraus_comm]

theorem crossMatrix_zero_right {α : Type} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    crossMatrix ψ 0 = 0 := by
  ext p p'
  simp [crossMatrix]

theorem crossMatrix_smul_self {α : Type} [Fintype α] [DecidableEq α] (r : ℂ) (ψ : α → ℂ) :
    crossMatrix (r • ψ) (r • ψ) = (r * star r) • crossMatrix ψ ψ := by
  ext p p'
  simp only [Pi.smul_apply, crossMatrix_apply, Matrix.smul_apply, smul_eq_mul, star_mul]
  ring

/-- The realization of the protocol on a cross matrix: every branch first
keeps only its own flag sector. -/
theorem flagAchievabilityProtocol_realization_apply_cross {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b))
        (Prod (QutritString n) (BellHalf b)) → ℂ) :
    (flagAchievabilityProtocol n b hp0 hp1).realization.map (crossMatrix Ψ Ψ') =
      ∑ o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2),
        MatrixMap.kron (flagLeafA n b o.1 o.2.1 o.2.2).map (flagLeafB n b o.1 o.2.1 o.2.2).map
          (crossMatrix
            (flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ)
            (flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ')) := by
  rw [flagAchievabilityProtocol_realization_apply]
  apply Finset.sum_congr rfl
  intro o _
  rw [flagAchievabilityInstrument_branch, prodIdRight_apply_cross,
    show (fun p : Prod (Prod (QutritString n) (BellHalf b))
          (Prod (QutritString n) (BellHalf b)) =>
        ∑ a, flagKraus (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 a p.1 * Ψ (a, p.2)) =
      flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ from
        (funext (flagKrausAmp_eq (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ)).symm,
    show (fun p : Prod (Prod (QutritString n) (BellHalf b))
          (Prod (QutritString n) (BellHalf b)) =>
        ∑ a, flagKraus (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 a p.1 * Ψ' (a, p.2)) =
      flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ' from
        (funext (flagKrausAmp_eq (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1 Ψ')).symm]

/-- The pure output of the outcome `(y, z)` for input flags `x`, in
tensor-power coordinates. -/
def flagOutputPure (n b : ℕ) (x y z : Fin n → Fin 2) : QutritString n × QutritString n → ℂ :=
  fun q => sectorPureAmp y z (flagRouting n b x y).S (labelEquiv n q)

/-- The leaves send the flagged input of flags `x` to the pure output. -/
theorem kron_flagLeaf_flagged {n b : ℕ} (x y z : Fin n → Fin 2) :
    MatrixMap.kron (flagLeafA n b x y z).map (flagLeafB n b x y z).map
      (rankOneMatrix (flaggedBellAmp n x b)) =
      rankOneMatrix (flagOutputPure n b x y z) := by
  rw [flagLeafA_map, flagLeafB_map]
  exact kron_leaf_flagged (flagRouting n b x y).e x y z (flagRouting n b x y).hTin
    (flagRouting n b x y).card_add (flaggedBellAmp_norm_sq x b)
    (fun X sa ta sa' ta' => kron_indKraus_apply _ _ _ _ X sa ta sa' ta')
    (kron_route_flagged_of_hK _ x y z (flagRouting n b x y).hTin (flagRouting n b x y).card_add
      (flagRouting n b x y).hS
      (fun ψ χ p p' => kron_indKraus_cross _ _ _ _ ψ χ p.1 p.2 p'.1 p'.2))

theorem zWeight_pos (n : ℕ) : 0 < zWeight n := zpow_pos (by norm_num) _

theorem zWeight_nonneg (n : ℕ) : 0 ≤ zWeight n := (zWeight_pos n).le

/-- On the flagged input with flags `x`, the protocol outputs the mixture, over
the outcome `(y, z)`, of the pure sector states. -/
theorem flagAchievabilityProtocol_realization_flagged {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x : Fin n → Fin 2) :
    (flagAchievabilityProtocol n b hp0 hp1).realization.map (rankOneMatrix (flaggedBellAmp n x b)) =
      ∑ y : Fin n → Fin 2, ∑ z : Fin n → Fin 2,
        (((flagChoiceWeight n b hp0 hp1 x y * zWeight n : ℝ) : ℂ)) •
          rankOneMatrix (flagOutputPure n b x y z) := by
  classical
  rw [show rankOneMatrix (flaggedBellAmp n x b) =
      crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n x b) from rfl,
    flagAchievabilityProtocol_realization_apply_cross]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    have hc : 0 ≤ flagChoiceWeight n b hp0 hp1 x y * zWeight n :=
      mul_nonneg (flagChoiceWeight_nonneg n b hp0 hp1 x y) (zWeight_nonneg n)
    have h1 : flagKrausAmp (flagChoiceWeight n b hp0 hp1 x y * zWeight n) x
        (flaggedBellAmp n x b) =
        ((Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n) : ℝ) : ℂ) •
          flaggedBellAmp n x b := by
      funext q
      rw [flagKrausAmp_flaggedBellAmp]
      simp only [ite_true, Pi.smul_apply, smul_eq_mul]
    have h2 : (((Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n) : ℝ) : ℂ)) *
        star (((Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n) : ℝ) : ℂ)) =
        ((flagChoiceWeight n b hp0 hp1 x y * zWeight n : ℝ) : ℂ) := by
      have hs : star (((Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n) : ℝ) : ℂ)) =
          ((Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n) : ℝ) : ℂ) := by simp
      rw [hs, ← Complex.ofReal_mul (Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n))
          (Real.sqrt (flagChoiceWeight n b hp0 hp1 x y * zWeight n)), Real.mul_self_sqrt hc]
    rw [h1, crossMatrix_smul_self, map_smul, ← rankOneMatrix_eq_crossMatrix,
      kron_flagLeaf_flagged, h2]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    rw [show flagKrausAmp (flagChoiceWeight n b hp0 hp1 a y * zWeight n) a
          (flaggedBellAmp n x b) = 0 from
        funext (fun q => by rw [flagKrausAmp_flaggedBellAmp _ _ _ q, ite_eq_right ha]; rfl),
      crossMatrix_zero_left, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The effective channel acts through the Bell-resource append. -/
theorem effectiveChannel_flagAchievabilityProtocol_map {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (X : CMatrix (Prod (QutritString n) (QutritString n))) :
    (effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).map X =
      (flagAchievabilityProtocol n b hp0 hp1).realization.map
        ((appendBellResource (a := QutritString n) (b := QutritString n) b).map X) := rfl

/-- Different flag strings do not leak into each other. -/
theorem effectiveChannel_flagAchievabilityProtocol_flagCross {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {x y : Fin n → Fin 2} (hxy : x ≠ y) :
    (effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).map (flagCrossMatrix n x y) = 0 := by
  rw [effectiveChannel_flagAchievabilityProtocol_map, appendBellResource_flagCrossMatrix,
    flagAchievabilityProtocol_realization_apply_cross]
  apply Finset.sum_eq_zero
  intro o _
  by_cases h : o.1 = x
  · have hy : o.1 ≠ y := fun hc => hxy (h.symm.trans hc)
    rw [show flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1
          (flaggedBellAmp n y b) = 0 from
        funext (fun q => by rw [flagKrausAmp_flaggedBellAmp _ _ _ q, ite_eq_right hy]; rfl),
      crossMatrix_zero_right, map_zero]
  · rw [show flagKrausAmp (flagChoiceWeight n b hp0 hp1 o.1 o.2.1 * zWeight n) o.1
          (flaggedBellAmp n x b) = 0 from
        funext (fun q => by rw [flagKrausAmp_flaggedBellAmp _ _ _ q, ite_eq_right h]; rfl),
      crossMatrix_zero_left, map_zero]

/-- The output of the protocol on the flagged string `x`: the mixture of the
two-register output sector states, in tensor-power coordinates. -/
theorem effectiveChannel_flagAchievabilityProtocol_matrix {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x : Fin n → Fin 2) :
    ((effectiveChannel b (flagAchievabilityProtocol n b hp0 hp1)).applyState
        (flaggedPureVector n x).state).matrix =
      (∑ y : Fin n → Fin 2, ((flagChoiceWeight n b hp0 hp1 x y : ℝ) : ℂ) •
        sectorOutput2 n y (flagRouting n b x y).S).submatrix (labelEquiv n) (labelEquiv n) := by
  rw [effectiveChannel_flagged_applyState]
  show (flagAchievabilityProtocol n b hp0 hp1).realization.map
      (rankOneMatrix (flaggedBellAmp n x b)) = _
  rw [flagAchievabilityProtocol_realization_flagged]
  ext q q'
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, rankOneMatrix_apply, flagOutputPure, ← sectorOutput2_eq_sum, Finset.mul_sum,
    Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The error of the protocol on one flagged string. -/
theorem traceNorm_effectiveChannel_flagAchievabilityProtocol (p : unitInterval) {n b : ℕ}
    (x : Fin n → Fin 2) :
    traceNorm (((effectiveChannel b
          (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))).applyState
        (flaggedPureVector n x).state).matrix -
      ((flaggedQutritState p).tensorPowerBipartite n).matrix) ≤
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain ((bellFlagCountFin x : ℕ)) b k *
        Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) (unitInterval.nonneg p) (unitInterval.le_one p) k) := by
  rw [effectiveChannel_flagAchievabilityProtocol_matrix, flaggedTarget_submatrix]
  have hsub : (∑ y : Fin n → Fin 2, ((flagChoiceWeight n b (unitInterval.nonneg p) (unitInterval.le_one p) x y : ℝ) : ℂ) •
        sectorOutput2 n y (flagRouting n b x y).S).submatrix (labelEquiv n) (labelEquiv n) -
      (∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y).submatrix
        (labelEquiv n) (labelEquiv n) =
      ((∑ y : Fin n → Fin 2, ((flagChoiceWeight n b (unitInterval.nonneg p) (unitInterval.le_one p) x y : ℝ) : ℂ) •
          sectorOutput2 n y (flagRouting n b x y).S) -
        ∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y).submatrix
          (labelEquiv n) (labelEquiv n) := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hsub, traceNorm_submatrix_labelEquiv]
  exact traceNorm_sum_sectorOutput2_sub_target2_le p n (bellFlagCountFin x) b
    (Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) (unitInterval.nonneg p) (unitInterval.le_one p))
    (Decoupling.Flagged.greedyAllocation_mem_probabilitySimplex n b (bellFlagCountFin x)
      (unitInterval.nonneg p) (unitInterval.le_one p))
    (fun k => greedyAllocation_capacity n b (unitInterval.nonneg p) (unitInterval.le_one p)
      (bellFlagCountFin x) k)
    (fun y => (flagRouting n b x y).S) (fun y => (flagRouting n b x y).hS)
    (fun y => (flagRouting n b x y).hcard)

/-- Different flag strings do not leak into each other through the reference. -/
theorem effectiveChannel_flagAchievabilityProtocol_offDiagonal (p : unitInterval) {n b : ℕ}
    {x y : Fin n → Fin 2} (hxy : x ≠ y) (i i' : QutritString n × QutritString n) :
    (((Channel.idChannel (Fin n → Fin 2)).prod
        (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p)))).applyState
      (flaggedPurification p n).state).matrix (x, i) (y, i') = 0 := by
  have h := kron_idChannel_apply_block_flagged
    ((effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))).map)
    p x y i i'
  show MatrixMap.kron (Channel.idChannel (Fin n → Fin 2)).map
      (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))).map
      (flaggedPurification p n).state.matrix (x, i) (y, i') = 0
  rw [h, effectiveChannel_flagAchievabilityProtocol_flagCross (unitInterval.nonneg p) (unitInterval.le_one p) hxy]
  simp

/-- The average conditional error of the protocol is at most the flagged error. -/
theorem flaggedConditionalError_effectiveChannel_le (p : unitInterval) (n b : ℕ) :
    flaggedConditionalError p n
        (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))) ≤
      Decoupling.Flagged.flaggedError n (p : ℝ) b := by
  have hstep : Decoupling.Flagged.flaggedError n (p : ℝ) b =
      ∑ x : Fin n → Fin 2, flaggedWeight p x *
        (2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain ((bellFlagCountFin x : ℕ)) b k *
          Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) (unitInterval.nonneg p) (unitInterval.le_one p) k)) := by
    unfold Decoupling.Flagged.flaggedError
    rw [sum_flaggedWeight_count n p (fun j : Fin (n + 1) =>
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain ((j : ℕ)) b k *
        Decoupling.Flagged.greedyAllocation n b j (unitInterval.nonneg p) (unitInterval.le_one p) k))]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : (∑ k : Fin (n + 1), Decoupling.Flagged.gain ((j : ℕ)) b k *
        Decoupling.Flagged.greedyAllocation n b j (unitInterval.nonneg p) (unitInterval.le_one p) k) =
        Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j :=
      (conditionalScore_greedy_eq_sum_gain n b (unitInterval.nonneg p) (unitInterval.le_one p) j).symm.trans
        (Decoupling.Flagged.conditionalOptimum_eq_greedyAllocation n b j (unitInterval.nonneg p) (unitInterval.le_one p)).symm
    rw [h1]
    ring
  rw [hstep]
  unfold flaggedConditionalError
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (flaggedWeight_nonneg p x)
  exact traceNorm_effectiveChannel_flagAchievabilityProtocol p x

/-- The worst-case error of the achievability protocol. -/
theorem flagAchievabilityProtocol_protocolError (p : unitInterval) (n b : ℕ) :
    protocolError b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p))
        ((flaggedQutritState p).tensorPowerBipartite n) ≤
      Decoupling.Flagged.flaggedError n (p : ℝ) b := by
  unfold protocolError
  rw [← extensionError_eq_canonicalPurificationError_of_purifies
    (effectiveChannel b (flagAchievabilityProtocol n b (unitInterval.nonneg p) (unitInterval.le_one p)))
    ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n)
    (flaggedPurification_purifies p n),
    extensionError_eq_flaggedConditionalError p n _
      (fun x y hxy i i' => effectiveChannel_flagAchievabilityProtocol_offDiagonal p hxy i i')]
  exact flaggedConditionalError_effectiveChannel_le p n b

/-- Achievability: the flagged variational error is an upper bound for the
operational error with a deterministic Bell-pair cap. -/
theorem iidOperationalError_le_flaggedError (p : unitInterval) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) ≤ Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  (operationalError_le_protocolError b _ _).trans (flagAchievabilityProtocol_protocolError p n b)

/-- The optimal error for a locally flagged state: the operational error of the
adaptive multi-round LOCC protocols with a deterministic cap of `b` Bell pairs
equals the finite variational expression, for every number of copies `n`, every
cap `b` and every `p` in the unit interval. -/
theorem iidOperationalError_eq_flaggedError (p : unitInterval) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) = Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  le_antisymm (iidOperationalError_le_flaggedError p n b) (flaggedError_le_iidOperationalError p n b)

end

end Decoupling.LOCC

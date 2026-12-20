import Decoupling.LOCC.ReliabilityReduction
import Decoupling.LOCC.ConversionPhysical

/-! # Operational entanglement cost is monotone under arbitrary adaptive LOCC

The IID protocol uses one independent copy of the tree on each input pair.
No Bell resource is required to implement a tree on its own specified inputs.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open Filter QIT Matrix

namespace Decoupling.LOCC

variable {a b c d x y u v : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] [Fintype u] [DecidableEq u] [Fintype v] [DecidableEq v]

private theorem swap_localPair (N : CMatrix (a × b)) (S : CMatrix (x × y)) :
    (Channel.reindex ((Equiv.prodComm a x).prodCongr (Equiv.prodComm b y))).map
      (localPair N S) = localPair S N := by
  ext p q
  rw [reindex_map_apply]
  exact mul_comm _ _

/-- Parallel composition on independent, possibly entangled pairs of registers. -/
theorem reliabilityParallel (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC x y u v) :
    ∃ R : MultiRoundLOCC (a × x) (b × y) (c × u) (d × v),
      ∀ (M : CMatrix (a × b)) (N : CMatrix (x × y)),
        R.realization.map (localPair M N) = localPair (P.realization.map M) (Q.realization.map N) := by
  let S := (Q.withIdle c d).reindex (Equiv.prodComm c x) (Equiv.prodComm d y)
    (Equiv.prodComm u c) (Equiv.prodComm v d)
  refine ⟨(P.withIdle x y).seq' S, ?_⟩
  intro M N
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply,
    MultiRoundLOCC.withIdle_localPair]
  unfold S
  rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    swap_localPair, MultiRoundLOCC.withIdle_localPair, swap_localPair]

private theorem iid_succ_pair (ρ : State (a × b)) (n : ℕ) :
    (ρ.tensorPowerBipartite (n + 1)).matrix =
      localPair ρ.matrix (ρ.tensorPowerBipartite n).matrix := by
  ext i j
  rfl

/-- The independent executions give a genuine adaptive tree at every block length. -/
theorem reliabilityIID (P : MultiRoundLOCC a b c d) (n : ℕ) :
    ∃ R : MultiRoundLOCC (TensorPower a n) (TensorPower b n) (TensorPower c n) (TensorPower d n),
      ∀ ρ : State (a × b), R.realization.applyState (ρ.tensorPowerBipartite n) =
        (P.realization.applyState ρ).tensorPowerBipartite n := by
  induction n with
  | zero =>
    let F := Channel.replacer (a := PUnit) (State.unit : State PUnit)
    refine ⟨.terminal F F, ?_⟩
    intro ρ
    change (F.prod F).applyState (ρ.tensorPowerBipartite 0) = _
    unfold F
    refine (replacer_prod_applyState State.unit State.unit (ρ.tensorPowerBipartite 0)).trans ?_
    apply State.ext
    ext i j
    change (1 : ℂ) * 1 = 1
    exact mul_one _
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨R, hR⟩ := reliabilityParallel P Q
    refine ⟨R, ?_⟩
    intro ρ
    apply State.ext
    change R.realization.map (ρ.tensorPowerBipartite (n + 1)).matrix = _
    rw [iid_succ_pair, iid_succ_pair, hR, ← hQ]
    rfl

/-- Prepend local initialization, then prepare and run the supplied channel.
The output preparation works uniformly for every input, even across type changes. -/
theorem reliabilityPostprocess {k t : ℕ} (ρ : State (a × b))
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b)
    {Φ : Channel (a × b) (c × d)} (hΦ : BellRealizable t Φ) :
    ∃ Q : MultiRoundLOCC (c × BellHalf (k+t)) (d × BellHalf (k+t)) c d,
      Q.maxBellCost ≤ k + t ∧
      preparationError (k+t) Q (Φ.applyState ρ) ≤ preparationError k P ρ := by
  let L : Channel c a := Channel.replacer ρ.marginalA
  let R : Channel d b := Channel.replacer ρ.marginalB
  have hP : BellRealizable k (effectiveChannel k P) := protocolEffectiveChannel_realizable P
  have hh := ((BellRealizable.localChannels L R).thenChannel hP).thenChannel hΦ
  rw [Nat.zero_add] at hh
  obtain ⟨Q, hQ, he⟩ := hh.protocol le_rfl
  refine ⟨Q, hQ, preparationError_le_of_forall _ _ _ (preparationError_nonneg _ _ _) ?_⟩
  intro τ
  let σ := (L.prod R).applyState τ
  refine le_trans ?_ (preparationErrorAt_le_preparationError k P ρ σ)
  unfold preparationErrorAt
  rw [he]
  change traceNorm (Φ.map ((effectiveChannel k P).applyState σ).matrix - Φ.map ρ.matrix) ≤ _
  rw [← map_sub]
  exact traceNorm_channel_map_le' Φ _

theorem reliabilityAchievable_mono (P : MultiRoundLOCC a b c d) (ρ : State (a × b))
    {r : ℝ≥0∞} (hr : achievablePrepRate ρ r) :
    achievablePrepRate (P.realization.applyState ρ) r := by
  obtain ⟨k, Q, he, hb⟩ := hr
  have step (n : ℕ) : ∃ T : MultiRoundLOCC (TensorPower c n × BellHalf (k n))
      (TensorPower d n × BellHalf (k n)) (TensorPower c n) (TensorPower d n),
      preparationError (k n) T ((P.realization.applyState ρ).tensorPowerBipartite n) ≤
        preparationError (k n) (Q n) (ρ.tensorPowerBipartite n) := by
    obtain ⟨R, hR⟩ := reliabilityIID P n
    obtain ⟨S, hz, hs⟩ := R.exists_zeroLabel_realization
    obtain ⟨T, _, ht⟩ := reliabilityPostprocess (ρ.tensorPowerBipartite n) (Q n)
      (BellRealizable.of_tree S hz)
    rw [hs, hR] at ht
    exact ⟨T, ht⟩
  choose T ht using step
  exact ⟨k, T, squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) ht he, hb⟩

/-- Monotonicity for the operational infimum, including arbitrary changes of local spaces. -/
theorem entanglementCost_realization_le (P : MultiRoundLOCC a b c d) (ρ : State (a × b)) :
    entanglementCost (P.realization.applyState ρ) ≤ entanglementCost ρ :=
  le_entanglementCost fun _ hr ↦
    entanglementCost_le_of_achievablePrepRate (reliabilityAchievable_mono P ρ hr)

theorem reliabilityEffective_mono (k : ℕ)
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b) (ρ : State (a × b)) :
    entanglementCost ((effectiveChannel k P).applyState ρ) ≤
      entanglementCost ((appendBellResource k).applyState ρ) :=
  entanglementCost_realization_le P ((appendBellResource k).applyState ρ)

end Decoupling.LOCC

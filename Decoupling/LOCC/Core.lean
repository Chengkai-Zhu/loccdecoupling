import QIT.Protocols.LOCC.ReferenceLift

/-!
# Adaptive finite multi-round LOCC

A protocol is a finite, possibly adaptive tree.  At each internal node one
party applies a finite local instrument and broadcasts its classical outcome;
both parties know that outcome in the continuation.  Leaves are products of
local channels.  Every instrument branch is included in the realization, so
there is no postselection.  Bell pairs are accounted per branch and the maximum
over complete classical transcripts is the deterministic per-run cost.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

universe u v w x y z

noncomputable section

private lemma isCompletelyPositive_sum
    {a : Type u} {b : Type v} {ι : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι]
    (Φ : ι → MatrixMap a b) (hΦ : ∀ i, MatrixMap.IsCompletelyPositive (Φ i)) :
    MatrixMap.IsCompletelyPositive (∑ i, Φ i) := by
  rw [MatrixMap.IsCompletelyPositive]
  have hchoi : MatrixMap.choi (∑ i, Φ i) = ∑ i, MatrixMap.choi (Φ i) := by
    ext p q
    simp only [MatrixMap.choi, LinearMap.sum_apply, Matrix.sum_apply]
  rw [hchoi]
  exact Matrix.posSemidef_sum Finset.univ fun i _ => hΦ i

/-- Compose every branch of an instrument with its outcome-conditioned channel.
The sum is CPTP because the instrument branches sum to a channel. -/
def instrumentChannel
    {a : Type u} {b : Type v} {c : Type w} {outcome : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype outcome]
    (M : FiniteInstrument a b outcome) (N : outcome → Channel b c) : Channel a c where
  map := ∑ result, (N result).map.comp (M.branch result)
  completelyPositive := by
    apply isCompletelyPositive_sum
    intro result
    exact MatrixMap.isCompletelyPositive_comp _ _
      (N result).completelyPositive (M.branch_completelyPositive result)
  tracePreserving := by
    intro X
    change ((∑ result, (N result).map.comp (M.branch result)) X).trace = X.trace
    rw [show (∑ result, (N result).map.comp (M.branch result)) X =
        ∑ result, (N result).map (M.branch result X) by simp]
    rw [Matrix.trace_sum]
    calc
      (∑ result, ((N result).map (M.branch result X)).trace) =
          ∑ result, (M.branch result X).trace := by
        apply Finset.sum_congr rfl
        intro result _
        exact (N result).tracePreserving _
      _ = X.trace := M.sum_trace_branch X
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive _
      (isCompletelyPositive_sum _ fun result =>
        MatrixMap.isCompletelyPositive_comp _ _
          (N result).completelyPositive (M.branch_completelyPositive result))

private lemma kron_add_right
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ Γ : MatrixMap c d) :
    MatrixMap.kron Φ (Ψ + Γ) = MatrixMap.kron Φ Ψ + MatrixMap.kron Φ Γ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron]
  show (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
      X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
        (Ψ (Matrix.single jc jc' 1) i.2 j.2 +
          Γ (Matrix.single jc jc' 1) i.2 j.2)) =
    ((∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Γ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, Finset.sum_add_distrib]

private lemma kron_sum_right
    {a : Type u} {b : Type v} {c : Type w} {d : Type x} {ι : Type y}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι]
    (Φ : MatrixMap a b) (Ψ : ι → MatrixMap c d) :
    MatrixMap.kron Φ (∑ i, Ψ i) = ∑ i, MatrixMap.kron Φ (Ψ i) := by
  classical
  have hsum : ∀ s : Finset ι,
      MatrixMap.kron Φ (∑ i ∈ s, Ψ i) = ∑ i ∈ s, MatrixMap.kron Φ (Ψ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply LinearMap.ext
        intro X
        ext i j
        simp [MatrixMap.kron]
        rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [kron_add_right, ih]
  simpa using hsum Finset.univ

/-- Tensor every branch of Bob's instrument with the identity on Alice. -/
def prodIdLeft
    {a : Type u} {b : Type v} {b' : Type w} {outcome : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) :
    FiniteInstrument (Prod a b) (Prod a b') outcome where
  branch result := MatrixMap.kron (Channel.idChannel a).map (M.branch result)
  branchTraceNonincreasingCP result :=
    MatrixMap.traceNonincreasingCP_id_kron (a := a)
      (M.branchTraceNonincreasingCP result)
  total := (Channel.idChannel a).prod M.total
  sum_branch_eq_total := by
    change (∑ result, MatrixMap.kron (Channel.idChannel a).map (M.branch result)) =
      MatrixMap.kron (Channel.idChannel a).map M.total.map
    rw [← M.sum_branch_eq_total, kron_sum_right]

@[simp] theorem prodIdLeft_branch
    {a : Type u} {b : Type v} {b' : Type w} {outcome : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) (result : outcome) :
    (prodIdLeft M (a := a)).branch result =
      MatrixMap.kron (Channel.idChannel a).map (M.branch result) := rfl

/-- A finite adaptive two-party LOCC tree with branchwise Bell-pair costs. -/
inductive MultiRoundLOCC : (a b c d : Type) →
    [Fintype a] → [DecidableEq a] → [Fintype b] → [DecidableEq b] →
    [Fintype c] → [DecidableEq c] → [Fintype d] → [DecidableEq d] → Type 1 where
  | terminal {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      (aliceChannel : Channel a c) (bobChannel : Channel b d) :
      MultiRoundLOCC a b c d
  | alice {a b c d a' outcome : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      [Fintype d] [DecidableEq d] [Fintype a'] [DecidableEq a'] [Fintype outcome]
      (instrument : FiniteInstrument a a' outcome)
      (bellCost : outcome → ℕ)
      (continuation : outcome → MultiRoundLOCC a' b c d) :
      MultiRoundLOCC a b c d
  | bob {a b c d b' outcome : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      [Fintype d] [DecidableEq d] [Fintype b'] [DecidableEq b'] [Fintype outcome]
      (instrument : FiniteInstrument b b' outcome)
      (bellCost : outcome → ℕ)
      (continuation : outcome → MultiRoundLOCC a b' c d) :
      MultiRoundLOCC a b c d

namespace MultiRoundLOCC

/-- The global CPTP channel computed by summing all classical branches. -/
def realization {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (P : MultiRoundLOCC a b c d) :
    Channel (Prod a b) (Prod c d) := by
  induction P with
  | terminal Φ Ψ => exact Φ.prod Ψ
  | alice M _ _ ih =>
      exact instrumentChannel (M.prodIdRight (R := _)) ih
  | bob M _ _ ih =>
      exact instrumentChannel (prodIdLeft M (a := _)) ih

/-- The largest Bell-pair consumption of any complete classical transcript. -/
def maxBellCost {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (P : MultiRoundLOCC a b c d) : ℕ := by
  induction P with
  | terminal _ _ => exact 0
  | alice _ cost _ ih =>
      exact Finset.univ.sup fun result => cost result + ih result
  | bob _ cost _ ih =>
      exact Finset.univ.sup fun result => cost result + ih result

/-- A deterministic cap on every run, not an average budget. -/
def WithinBellBudget {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (P : MultiRoundLOCC a b c d) (budget : ℕ) : Prop :=
  P.maxBellCost ≤ budget

/-- Embed Lean-QIT's one-way definition as one Alice instrument followed by
outcome-conditioned local channels. -/
def ofOneWay {a b c d outcome : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) : MultiRoundLOCC a b c d :=
  .alice L.aliceInstrument (fun _ => 0)
    (fun result => .terminal (Channel.idChannel c) (L.bobChannel result))

private lemma id_comp_left
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma id_comp_right
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The adaptive-tree embedding has exactly the original one-way realization. -/
theorem ofOneWay_realization_map {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) :
    (ofOneWay L).realization.map = L.toChannel.map := by
  rw [L.toChannel_map]
  apply LinearMap.ext
  intro X
  simp only [ofOneWay, realization, instrumentChannel, Channel.prod,
    FiniteInstrument.prodIdRight_branch, LinearMap.sum_apply, LinearMap.comp_apply]
  change (∑ result,
      MatrixMap.kron (Channel.idChannel c).map (L.bobChannel result).map
        (MatrixMap.kron (L.aliceInstrument.branch result)
          (Channel.idChannel b).map X)) =
    ∑ result, MatrixMap.kron (L.aliceInstrument.branch result)
      (L.bobChannel result).map X
  apply Finset.sum_congr rfl
  intro result _
  calc
    _ = MatrixMap.kron
        ((Channel.idChannel c).map.comp (L.aliceInstrument.branch result))
        ((L.bobChannel result).map.comp (Channel.idChannel b).map) X :=
      MatrixMap.kron_comp_apply_general _ _ _ _ X
    _ = _ := by rw [id_comp_left, id_comp_right]

@[simp] theorem ofOneWay_maxBellCost {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) : (ofOneWay L).maxBellCost = 0 := by
  simp [ofOneWay, maxBellCost]

/-- Prepend an arbitrary local channel on Alice's system with one deterministic
classical outcome.  This is exact local preprocessing, not a new resource assumption. -/
def prependAlice {a₀ a b c d : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (Φ : Channel a₀ a) : MultiRoundLOCC a₀ b c d :=
  .alice (FiniteInstrument.ofChannel Φ) (fun _ => 0) (fun _ => P)

/-- Prepend an arbitrary local channel on Bob's system. -/
def prependBob {a b₀ b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b₀] [DecidableEq b₀] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (Ψ : Channel b₀ b) : MultiRoundLOCC a b₀ c d :=
  .bob (FiniteInstrument.ofChannel Ψ) (fun _ => 0) (fun _ => P)

@[simp] theorem prependAlice_realization_map {a₀ a b c d : Type}
    [Fintype a₀] [DecidableEq a₀] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a₀ a) (P : MultiRoundLOCC a b c d) :
    (P.prependAlice Φ).realization.map =
      P.realization.map.comp (Φ.prod (Channel.idChannel b)).map := by
  simp [prependAlice, realization, instrumentChannel, Channel.prod, FiniteInstrument.ofChannel]

@[simp] theorem prependBob_realization_map {a b₀ b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b₀] [DecidableEq b₀]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : Channel b₀ b) (P : MultiRoundLOCC a b c d) :
    (P.prependBob Ψ).realization.map =
      P.realization.map.comp ((Channel.idChannel a).prod Ψ).map := by
  simp [prependBob, realization, instrumentChannel, Channel.prod, FiniteInstrument.ofChannel]

@[simp] theorem prependAlice_maxBellCost {a₀ a b c d : Type}
    [Fintype a₀] [DecidableEq a₀] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a₀ a) (P : MultiRoundLOCC a b c d) :
    (P.prependAlice Φ).maxBellCost = P.maxBellCost := by
  simp [prependAlice, maxBellCost]

@[simp] theorem prependBob_maxBellCost {a b₀ b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b₀] [DecidableEq b₀]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : Channel b₀ b) (P : MultiRoundLOCC a b c d) :
    (P.prependBob Ψ).maxBellCost = P.maxBellCost := by
  simp [prependBob, maxBellCost]

private theorem kron_comp_channel_map
    {a₀ a b₀ b c d : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype b₀] [DecidableEq b₀]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) (F : Channel a₀ a) (G : Channel b₀ b) :
    (Φ.prod Ψ).map.comp (F.prod G).map = ((Φ.comp F).prod (Ψ.comp G)).map := by
  apply LinearMap.ext
  intro X
  exact MatrixMap.kron_comp_apply_general Φ.map Ψ.map F.map G.map X

/-- Postcompose every terminal leaf with the same local channel on Alice. -/
def postprocessAlice {a b c c' d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (Φ : Channel c c') : MultiRoundLOCC a b c' d := by
  induction P with
  | terminal A B => exact .terminal (Φ.comp A) B
  | alice M cost next ih => exact .alice M cost (fun result => ih result Φ)
  | bob M cost next ih => exact .bob M cost (fun result => ih result Φ)

/-- Postcompose every terminal leaf with the same local channel on Bob. -/
def postprocessBob {a b c d d' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (P : MultiRoundLOCC a b c d) (Ψ : Channel d d') : MultiRoundLOCC a b c d' := by
  induction P with
  | terminal A B => exact .terminal A (Ψ.comp B)
  | alice M cost next ih => exact .alice M cost (fun result => ih result Ψ)
  | bob M cost next ih => exact .bob M cost (fun result => ih result Ψ)

@[simp] theorem postprocessAlice_terminal {a b c c' d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (A : Channel a c) (B : Channel b d) (Φ : Channel c c') :
    (terminal A B).postprocessAlice Φ = terminal (Φ.comp A) B := rfl

@[simp] theorem postprocessAlice_alice {a b c c' d a' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d) (Φ : Channel c c') :
    (alice M cost next).postprocessAlice Φ =
      alice M cost (fun result => (next result).postprocessAlice Φ) := rfl

@[simp] theorem postprocessAlice_bob {a b c c' d b' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d) (Φ : Channel c c') :
    (bob M cost next).postprocessAlice Φ =
      bob M cost (fun result => (next result).postprocessAlice Φ) := rfl

@[simp] theorem postprocessBob_terminal {a b c d d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (A : Channel a c) (B : Channel b d) (Ψ : Channel d d') :
    (terminal A B).postprocessBob Ψ = terminal A (Ψ.comp B) := rfl

@[simp] theorem postprocessBob_alice {a b c d d' a' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d) (Ψ : Channel d d') :
    (alice M cost next).postprocessBob Ψ =
      alice M cost (fun result => (next result).postprocessBob Ψ) := rfl

@[simp] theorem postprocessBob_bob {a b c d d' b' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d) (Ψ : Channel d d') :
    (bob M cost next).postprocessBob Ψ =
      bob M cost (fun result => (next result).postprocessBob Ψ) := rfl

@[simp] theorem postprocessAlice_realization_map {a b c c' d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (Φ : Channel c c') (P : MultiRoundLOCC a b c d) :
    (P.postprocessAlice Φ).realization.map =
      (Φ.prod (Channel.idChannel d)).map.comp P.realization.map := by
  induction P with
  | terminal A B =>
      simp only [postprocessAlice_terminal, realization]
      rw [kron_comp_channel_map Φ (Channel.idChannel _) A B]
      simp only [Channel.prod]
      rw [show ((Channel.idChannel _).comp B).map = B.map from id_comp_left B.map]
  | alice M cost next ih =>
      simp only [postprocessAlice_alice, realization, instrumentChannel]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result, ((next result).postprocessAlice Φ).realization.map
          (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X)) =
        (Φ.prod (Channel.idChannel _)).map
          (∑ result, (next result).realization.map
            (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Φ) _
  | bob M cost next ih =>
      simp only [postprocessAlice_bob, realization, instrumentChannel]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result, ((next result).postprocessAlice Φ).realization.map
          (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X)) =
        (Φ.prod (Channel.idChannel _)).map
          (∑ result, (next result).realization.map
            (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Φ) _

@[simp] theorem postprocessBob_realization_map {a b c d d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Ψ : Channel d d') (P : MultiRoundLOCC a b c d) :
    (P.postprocessBob Ψ).realization.map =
      ((Channel.idChannel c).prod Ψ).map.comp P.realization.map := by
  induction P with
  | terminal A B =>
      simp only [postprocessBob_terminal, realization]
      rw [kron_comp_channel_map (Channel.idChannel _) Ψ A B]
      simp only [Channel.prod]
      rw [show ((Channel.idChannel _).comp A).map = A.map from id_comp_left A.map]
  | alice M cost next ih =>
      simp only [postprocessBob_alice, realization, instrumentChannel]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result, ((next result).postprocessBob Ψ).realization.map
          (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X)) =
        ((Channel.idChannel _).prod Ψ).map
          (∑ result, (next result).realization.map
            (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Ψ) _
  | bob M cost next ih =>
      simp only [postprocessBob_bob, realization, instrumentChannel]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result, ((next result).postprocessBob Ψ).realization.map
          (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X)) =
        ((Channel.idChannel _).prod Ψ).map
          (∑ result, (next result).realization.map
            (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Ψ) _

@[simp] theorem postprocessAlice_maxBellCost {a b c c' d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c'] [Fintype d] [DecidableEq d]
    (Φ : Channel c c') (P : MultiRoundLOCC a b c d) :
    (P.postprocessAlice Φ).maxBellCost = P.maxBellCost := by
  induction P with
  | terminal A B => rfl
  | alice M cost next ih =>
      simp only [postprocessAlice_alice, maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result Φ)
  | bob M cost next ih =>
      simp only [postprocessAlice_bob, maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result Φ)

@[simp] theorem postprocessBob_maxBellCost {a b c d d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Ψ : Channel d d') (P : MultiRoundLOCC a b c d) :
    (P.postprocessBob Ψ).maxBellCost = P.maxBellCost := by
  induction P with
  | terminal A B => rfl
  | alice M cost next ih =>
      simp only [postprocessBob_alice, maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result Ψ)
  | bob M cost next ih =>
      simp only [postprocessBob_bob, maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result Ψ)

/-- A complete classical path through a protocol tree. -/
inductive Transcript : {a b c d : Type} →
    [Fintype a] → [DecidableEq a] → [Fintype b] → [DecidableEq b] →
    [Fintype c] → [DecidableEq c] → [Fintype d] → [DecidableEq d] →
    MultiRoundLOCC a b c d → Type 1 where
  | terminal {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      (Φ : Channel a c) (Ψ : Channel b d) : Transcript (.terminal Φ Ψ)
  | alice {a b c d a' outcome : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      [Fintype d] [DecidableEq d] [Fintype a'] [DecidableEq a'] [Fintype outcome]
      (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
      (next : outcome → MultiRoundLOCC a' b c d) (result : outcome)
      (tail : Transcript (next result)) : Transcript (.alice M cost next)
  | bob {a b c d b' outcome : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      [Fintype d] [DecidableEq d] [Fintype b'] [DecidableEq b'] [Fintype outcome]
      (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
      (next : outcome → MultiRoundLOCC a b' c d) (result : outcome)
      (tail : Transcript (next result)) : Transcript (.bob M cost next)

/-- Bell pairs consumed along one particular run. -/
def Transcript.bellCost {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] {P : MultiRoundLOCC a b c d} (t : P.Transcript) : ℕ := by
  induction t with
  | terminal _ _ => exact 0
  | alice _ cost _ result _ ih => exact cost result + ih
  | bob _ cost _ result _ ih => exact cost result + ih

/-- Every complete run obeys the protocol's deterministic Bell-pair cap. -/
theorem transcriptBellCost_le_maxBellCost {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {P : MultiRoundLOCC a b c d} (t : P.Transcript) :
    t.bellCost ≤ P.maxBellCost := by
  induction t with
  | terminal Φ Ψ => exact Nat.zero_le _
  | alice M cost next result tail ih =>
      exact (Nat.add_le_add_left ih (cost result)).trans
        (Finset.le_sup (f := fun result => cost result + (next result).maxBellCost)
          (Finset.mem_univ result))
  | bob M cost next result tail ih =>
      exact (Nat.add_le_add_left ih (cost result)).trans
        (Finset.le_sup (f := fun result => cost result + (next result).maxBellCost)
          (Finset.mem_univ result))

end MultiRoundLOCC

export MultiRoundLOCC (terminal realization maxBellCost WithinBellBudget ofOneWay
  ofOneWay_realization_map ofOneWay_maxBellCost transcriptBellCost_le_maxBellCost)

end

end Decoupling.LOCC

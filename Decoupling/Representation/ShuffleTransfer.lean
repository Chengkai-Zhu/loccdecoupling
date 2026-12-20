import Decoupling.LOCC.Preparation
import Decoupling.Representation.ShuffleMessage
import Decoupling.Achievability.RegisterLayout

/-!
# Correctness of the coherent decoder transfer

A rectangular matrix identity for the successful branches determines the
whole protocol on the support. Both the in-band and classical failure
mechanisms give the same product replacement. The physical decoder uses
the classical announcement to avoid enlarging the teleportation register.
-/

open scoped MatrixOrder ComplexOrder
open QIT Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {X A B Y K L I W : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem trace_transport (V : Matrix X Y ℂ) (M : CMatrix (Y × K)) :
    partialTraceB (Matrix.kronecker V (1 : CMatrix K) * M *
       (Matrix.kronecker V (1 : CMatrix K))ᴴ) = V * partialTraceB M * Vᴴ := by
  ext i j
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

private theorem unpack_prod (T : Matrix Y B ℂ) (ht : Tᴴ * T = 1) (β : State B)
    (M : CMatrix (A × B)) :
    ((Channel.idChannel A).prod (unpackMessage T ht β)).map
      (Matrix.kronecker (1 : CMatrix A) T * M * (Matrix.kronecker (1 : CMatrix A) T)ᴴ) = M := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  let N := Matrix.kronecker (1 : CMatrix A) T * M * (Matrix.kronecker (1 : CMatrix A) T)ᴴ
  have hN : (Matrix.of fun i j ↦ N (a,i) (a',j)) =
      T * (Matrix.of fun i j ↦ M (a,i) (a',j)) * Tᴴ := by
    ext i j
    simp [N, Matrix.mul_apply, Matrix.kronecker, Matrix.one_apply, Fintype.sum_prod_type,
      apply_ite, ite_mul]
  change MatrixMap.kron (Channel.idChannel A).map (unpackMessage T ht β).map N (a,b) (a',b') = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (unpackMessage T ht β).map (Matrix.of fun i j ↦ N (a,i) (a',j)) b b' = _
  rw [hN, unpackMessage_recovers]
  rfl

/-- Decode locally, send the message, then unpack it jointly with Bob's retained data. -/
def transferChannel (T : Matrix (L × Y) B ℂ) (ht : Tᴴ * T = 1) (f : L)
    (J : Matrix ((L × A) × K) X ℂ) (hj : Jᴴ * J ≤ 1) (α : State A) (β : State B) :
    Channel (X × Y) (A × B) :=
  ((Channel.idChannel A).prod (unpackMessage T ht β)).comp
    ((Channel.reindex (moveMessage L A Y)).comp
      ((localDecode J hj ((flagState f).prod α)).prod (Channel.idChannel Y)))

theorem transferChannel_cost {t : ℕ} (T : Matrix (BellHalf t × Y) B ℂ)
    (ht : Tᴴ * T = 1) (f : BellHalf t) (J : Matrix ((BellHalf t × A) × K) X ℂ)
    (hj : Jᴴ * J ≤ 1) (α : State A) (β : State B) :
    BellRealizable t (transferChannel T ht f J hj α β) :=
  BellRealizable.decodeTransfer _ _ _ _

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq I] in
private theorem reassoc (V : Matrix X Y ℂ) (U : Matrix Y I ℂ) (M : CMatrix I) :
    V * (U * M * Uᴴ) * Vᴴ = V * U * M * (V * U)ᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq I] [DecidableEq W] in
/-- The successful branch is independent of the way the failure outcome is sent. -/
theorem unpack_moved_success (T : Matrix (L × Y) B ℂ) (ht : Tᴴ * T = 1) (β : State B)
    (J : Matrix ((L × A) × K) X ℂ) (C : Matrix (X × Y) I ℂ)
    (E : Matrix (A × B) W ℂ) (D : Matrix (W × K) I ℂ)
    (hmatch : movedDecoder Y J * C = Matrix.kronecker (Matrix.kronecker (1 : CMatrix A) T)
      (1 : CMatrix K) * (Matrix.kronecker E (1 : CMatrix K) * D)) (M : CMatrix I) :
    ((Channel.idChannel A).prod (unpackMessage T ht β)).map
      (partialTraceB (movedDecoder Y J * (C * M * Cᴴ) * (movedDecoder Y J)ᴴ)) =
        E * partialTraceB (D * M * Dᴴ) * Eᴴ := by
  rw [reassoc, hmatch, ← reassoc, ← reassoc, trace_transport, trace_transport, unpack_prod]

theorem transferChannel_apply (T : Matrix (L × Y) B ℂ) (ht : Tᴴ * T = 1) (f : L)
    (hf : ∀ y b, T (f,y) b = 0) (J : Matrix ((L × A) × K) X ℂ) (hj : Jᴴ * J ≤ 1)
    (α : State A) (β : State B) (C : Matrix (X × Y) I ℂ) (hc : Cᴴ * C = 1)
    (E : Matrix (A × B) W ℂ) (he : Eᴴ * E = 1) (D : Matrix (W × K) I ℂ)
    (hmatch : movedDecoder Y J * C = Matrix.kronecker (Matrix.kronecker (1 : CMatrix A) T)
      (1 : CMatrix K) * (Matrix.kronecker E (1 : CMatrix K) * D)) (M : CMatrix I) :
    (transferChannel T ht f J hj α β).map (C * M * Cᴴ) =
      E * partialTraceB (D * M * Dᴴ) * Eᴴ + (M * (1 - Dᴴ * D)).trace • (α.prod β).matrix := by
  obtain ⟨N,hN⟩ := move_decode_branches J hj α f (C * M * Cᴴ)
  have h : (transferChannel T ht f J hj α β).map (C * M * Cᴴ) =
      E * partialTraceB (D * M * Dᴴ) * Eᴴ + N.trace • (α.prod β).matrix := by
    unfold transferChannel
    simp only [Channel.comp, LinearMap.comp_apply, hN, map_add]
    rw [unpack_moved_success T ht β J C E D hmatch, Channel.prod_map_kronecker,
      unpackMessage_discards T ht β f hf,
      Channel.idChannel_map_eq_linearMap_id, LinearMap.id_apply]
    unfold Matrix.kronecker
    rw [Matrix.kronecker_smul]
    rfl
  have hn := congrArg Matrix.trace h
  rw [Channel.tracePreserving, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    hc, Matrix.mul_one, Matrix.trace_add, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, he, Matrix.mul_one, partialTraceB_trace, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_smul, smul_eq_mul,
    State.trace_eq_one, mul_one] at hn
  rw [h, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    show N.trace = M.trace - (M * (Dᴴ * D)).trace by exact eq_sub_of_add_eq' hn.symm]

/-- Blockwise lifting works for arbitrary matrices and any reference. -/
theorem decoder_present {R : Type} [Fintype R] [DecidableEq R]
    (C : Matrix X I ℂ) (post : Channel X A) (Φ : Channel I A)
    (hm : ∀ M : CMatrix I, post.map (C * M * Cᴴ) = Φ.map M) (Y : CMatrix (I × R)) :
    ((Channel.idChannel R).prod post).map (present C Y) =
    (Channel.reindex (Equiv.prodComm A R)).map ((Φ.prod (Channel.idChannel R)).map Y) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [reindex_map_apply]
  change MatrixMap.kron (Channel.idChannel R).map post.map (present C Y) (i,a) (j,b) =
    MatrixMap.kron Φ.map (Channel.idChannel R).map Y (a,i) (b,j)
  rw [MatrixMap.kron_idChannel_left_apply_slice, MatrixMap.kron_idChannel_apply_slice]
  let M := Matrix.of fun x y ↦ Y (x,i) (y,j)
  have h : (Matrix.of fun x y ↦ present C Y (i,x) (j,y)) = C * M * Cᴴ := by
    ext x y
    exact present_apply C Y (i,x) (j,y)
  change post.map (Matrix.of fun x y ↦ present C Y (i,x) (j,y)) a b = Φ.map M a b
  rw [h, hm]

end

end Decoupling.Representation

/-!
## Classical outcomes with a common physical Bell supply

Alice acts on the data alone and broadcasts the instrument outcome. Each
continuation has access to the same untouched Bell registers. The output
sums over all outcomes, including any failure branches.
-/

namespace Decoupling.LOCC
noncomputable section

variable {t : ℕ} {X Y Z A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

private theorem aliceBranch_append (t : ℕ) (F : MatrixMap X Z) (N : CMatrix (X × Y)) :
    MatrixMap.kron (MatrixMap.kron F (Channel.idChannel (BellHalf t)).map)
      (Channel.idChannel (Y × BellHalf t)).map ((appendBellResource t).map N) =
    (appendBellResource t).map (MatrixMap.kron F (Channel.idChannel Y).map N) := by
  ext ⟨⟨z,u⟩,y,v⟩ ⟨⟨z',u'⟩,y',v'⟩
  erw [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_apply_slice,
    appendBellResource_apply, MatrixMap.kron_idChannel_apply_slice]
  let c := (bellResource t).matrix (u,v) (u',v')
  let S : CMatrix X := fun i j ↦ N (i,y) (j,y')
  have he : (fun i j ↦ (appendBellResource t).map N ((i,u),y,v) ((j,u'),y',v')) =
      c • S := by
    funext i j
    rw [appendBellResource_apply]
    exact mul_comm _ _
  change F (fun i j ↦ (appendBellResource t).map N ((i,u),y,v) ((j,u'),y',v')) z z' =
    F S z z' * c
  rw [he, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Alice may select an adaptive continuation by a local instrument at no extra
Bell cost. All continuations respect the same cap, even on zero-probability paths. -/
theorem BellRealizable.aliceInstrument (M : FiniteInstrument X Z I)
    (Φ : I → Channel (Z × Y) (A × B)) (hΦ : ∀ i, BellRealizable t (Φ i)) :
    ∃ Ψ : Channel (X × Y) (A × B), BellRealizable t Ψ ∧ ∀ N : CMatrix (X × Y),
      Ψ.map N = ∑ i, (Φ i).map (MatrixMap.kron (M.branch i) (Channel.idChannel Y).map N) := by
  unfold BellRealizable at hΦ
  choose P hp hP using hΦ
  let T := MultiRoundLOCC.alice (M.prodIdRight (R := BellHalf t)) (fun _ ↦ 0) P
  refine ⟨instrumentChannel (M.prodIdRight (R := Y)) Φ, ⟨T, ?_, ?_⟩, ?_⟩
  · simp only [T, MultiRoundLOCC.maxBellCost, zero_add]
    exact Finset.sup_le fun i _ ↦ hp i
  · intro N
    simp only [T, MultiRoundLOCC.realization, instrumentChannel,
      FiniteInstrument.prodIdRight_branch, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aliceBranch_append]
    exact hP i _
  · intro N
    simp only [instrumentChannel, FiniteInstrument.prodIdRight_branch, LinearMap.sum_apply,
      LinearMap.comp_apply]

end
end Decoupling.LOCC

/-!
## Classical outcome of the local decoding instrument

Alice records a Boolean outcome before the teleportation step. Only the true
branch sends a quantum register. The other branch can discard both local
inputs, including the unused physical supply.
-/

namespace Decoupling.Representation
noncomputable section

variable {X Y A B K L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

private theorem branch_tni (S F : MatrixMap X A) (hS : MatrixMap.IsCompletelyPositive S)
    (hF : MatrixMap.IsCompletelyPositive F) (T : Channel X A) (ht : S + F = T.map) :
    MatrixMap.TraceNonincreasingCP S := by
  refine ⟨hS, fun M hM ↦ ?_⟩
  have h := T.tracePreserving M
  rw [← ht, LinearMap.add_apply, Matrix.trace_add] at h
  rw [← h, Complex.add_re]
  exact le_add_of_nonneg_right
    (MatrixMap.isCompletelyPositive_mapsPositive F hF M hM).trace_nonneg.1

/-- The successful operation and the complementary effect are an exhaustive
two-outcome instrument even on inputs outside the sampled subspace. -/
theorem exists_decodeInstrument (J : Matrix (A × K) X ℂ) (hj : Jᴴ * J ≤ 1) (α : State A) :
    ∃ M : FiniteInstrument X A Bool,
      (∀ N, M.branch true N = partialTraceB (J * N * Jᴴ)) ∧
      M.branch false = decoderFallback J α := by
  let S := (Channel.traceOutRight A K).map.comp (MatrixMap.ofKraus fun _ : Unit ↦ J)
  have hs : MatrixMap.IsCompletelyPositive S :=
    MatrixMap.isCompletelyPositive_comp _ _ (Channel.traceOutRight A K).completelyPositive
      (MatrixMap.ofKraus_completelyPositive _)
  have he (N : CMatrix X) : S N = partialTraceB (J * N * Jᴴ) := by
    simp only [S, LinearMap.comp_apply, MatrixMap.ofKraus, Fintype.sum_unique]
    rfl
  let T := localDecode J hj α
  let F := decoderFallback J α
  have hf := decoderFallback_cp J α
  have ht : S + F = T.map := by
    apply LinearMap.ext
    intro N
    rw [LinearMap.add_apply, he, decoderFallback_apply J hj, localDecode_apply]
  refine ⟨{ branch := fun i ↦ if i then S else F
            branchTraceNonincreasingCP := ?_
            total := T
            sum_branch_eq_total := ?_ }, he, rfl⟩
  · intro i
    cases i
    · exact branch_tni F S hf hs T ((add_comm F S).trans ht)
    · exact branch_tni S F hs hf T ht
  · simpa [Fintype.sum_bool, add_comm] using ht

/-- The failure continuation is a pair of local replacers. It ignores
the entire Bell supply, and so works with any scheduled budget. -/
theorem decoderFailure_realizable (X Y : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (t : ℕ) (α : State A) (β : State B) :
    BellRealizable t ((Channel.replacer (a := X) α).prod (Channel.replacer (a := Y) β)) := by
  refine ⟨.terminal (Channel.replacer α) (Channel.replacer β), Nat.zero_le _, ?_⟩
  intro M
  change MatrixMap.kron (Channel.replacer α).map (Channel.replacer β).map
    ((appendBellResource t).map M) =
      MatrixMap.kron (Channel.replacer α).map (Channel.replacer β).map M
  rw [replacer_prod_map, replacer_prod_map, Channel.tracePreserving]

omit [DecidableEq K] in
/-- Moving the successful payload preserves every off-diagonal block on
Bob's side. This identity applies to non-normalized branch matrices. -/
theorem move_decode_success (J : Matrix ((L × A) × K) X ℂ)
    (S : MatrixMap X (L × A)) (hs : ∀ N, S N = partialTraceB (J * N * Jᴴ))
    (M : CMatrix (X × Y)) :
    (Channel.reindex (moveMessage L A Y)).map
      (MatrixMap.kron S (Channel.idChannel Y).map M) =
      partialTraceB (movedDecoder Y J * M * (movedDecoder Y J)ᴴ) := by
  ext ⟨a,l,y⟩ ⟨a',l',y'⟩
  rw [reindex_map_apply, MatrixMap.kron_idChannel_apply_slice]
  change S (Matrix.of fun i j ↦ M (i,y) (j,y')) (l,a) (l',a') = _
  rw [hs]
  simp [partialTraceB, movedDecoder, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

end
end Decoupling.Representation

/-!
## Transfer after a classical success announcement

The success outcome alone triggers teleportation. Bob receives the classical
outcome before he acts. On failure both parties use local replacers and ignore
the unused Bell pairs. The output identity retains both branches.
-/

namespace Decoupling.Representation
noncomputable section

variable {X A B Y K I W : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] {t : ℕ}

private theorem classical_branches (T : Matrix (BellHalf t × Y) B ℂ) (ht : Tᴴ * T = 1)
    (J : Matrix ((BellHalf t × A) × K) X ℂ) (hj : Jᴴ * J ≤ 1)
    (α : State A) (β : State B) :
    ∃ Q : Channel (X × Y) (A × B), BellRealizable t Q ∧ ∀ M, ∃ z : ℂ,
      Q.map M = ((Channel.idChannel A).prod (unpackMessage T ht β)).map
        (partialTraceB (movedDecoder Y J * M * (movedDecoder Y J)ᴴ)) +
        z • (α.prod β).matrix := by
  obtain ⟨D,hs,_⟩ := exists_decodeInstrument J hj ((bellResource t).marginalA.prod α)
  let ok := ((Channel.idChannel A).prod (unpackMessage T ht β)).comp
    (Channel.reindex (moveMessage (BellHalf t) A Y))
  let fail : Channel ((BellHalf t × A) × Y) (A × B) :=
    (Channel.replacer α).prod (Channel.replacer β)
  let Φ : Bool → Channel ((BellHalf t × A) × Y) (A × B) := fun b ↦ if b then ok else fail
  have hp : ∀ b, BellRealizable t (Φ b) := by
    intro b
    cases b
    · exact decoderFailure_realizable _ _ t α β
    · exact (BellRealizable.transfer A Y t).thenChannel
        (BellRealizable.localChannels _ _)
  obtain ⟨Q,hq,hQ⟩ := BellRealizable.aliceInstrument D Φ hp
  refine ⟨Q,hq,fun M ↦ ⟨(MatrixMap.kron (D.branch false) (Channel.idChannel Y).map M).trace, ?_⟩⟩
  rw [hQ, Fintype.sum_bool]
  change ((Channel.idChannel A).prod (unpackMessage T ht β)).map
    ((Channel.reindex (moveMessage (BellHalf t) A Y)).map
      (MatrixMap.kron (D.branch true) (Channel.idChannel Y).map M)) +
    MatrixMap.kron (Channel.replacer α).map (Channel.replacer β).map
      (MatrixMap.kron (D.branch false) (Channel.idChannel Y).map M) = _
  rw [move_decode_success J _ hs, replacer_prod_map]

/-- The channel and its physical cost precede the choice of supported
input. The failure probability is recovered from trace preservation. -/
theorem exists_classicalTransfer (T : Matrix (BellHalf t × Y) B ℂ) (ht : Tᴴ * T = 1)
    (J : Matrix ((BellHalf t × A) × K) X ℂ) (hj : Jᴴ * J ≤ 1)
    (α : State A) (β : State B) (C : Matrix (X × Y) I ℂ) (hc : Cᴴ * C = 1)
    (E : Matrix (A × B) W ℂ) (he : Eᴴ * E = 1) (D : Matrix (W × K) I ℂ)
    (hmatch : movedDecoder Y J * C = Matrix.kronecker (Matrix.kronecker (1 : CMatrix A) T)
      (1 : CMatrix K) * (Matrix.kronecker E (1 : CMatrix K) * D)) :
    ∃ Q : Channel (X × Y) (A × B), BellRealizable t Q ∧ ∀ M : CMatrix I,
      Q.map (C * M * Cᴴ) = E * partialTraceB (D * M * Dᴴ) * Eᴴ +
        (M * (1 - Dᴴ * D)).trace • (α.prod β).matrix := by
  obtain ⟨Q,hq,hQ⟩ := classical_branches T ht J hj α β
  refine ⟨Q,hq,fun M ↦ ?_⟩
  obtain ⟨z,hz⟩ := hQ (C * M * Cᴴ)
  rw [unpack_moved_success T ht β J C E D hmatch] at hz
  have hn := congrArg Matrix.trace hz
  rw [Channel.tracePreserving, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    hc, Matrix.mul_one, Matrix.trace_add, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, he, Matrix.mul_one, partialTraceB_trace, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_smul, smul_eq_mul,
    State.trace_eq_one, mul_one] at hn
  rw [hz, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    show z = M.trace - (M * (Dᴴ * D)).trace by exact eq_sub_of_add_eq' hn.symm]

end
end Decoupling.Representation

import Decoupling.LOCC.RepairOracleAction

/-!
# Reading Alice's address and running the selected continuation

The measurement discards the address and preserves the local data and the
physical Bell halves. Each possible outcome selects a continuation with
the same input supply. All branches contribute to the final channel.
-/

open QIT Matrix
open scoped ComplexOrder
namespace Decoupling.LOCC
noncomputable section

variable {a b c d I x : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
  [Fintype x] [DecidableEq x]

private def readoutK (a x : Type) [DecidableEq a] [DecidableEq x] (i : I) :
    Matrix (a × x) ((I × a) × x) ℂ :=
  (1 : CMatrix ((I × a) × x)).submatrix (fun u ↦ ((i,u.1),u.2)) (Equiv.refl _)

private theorem readoutK_map (i : I) (M : CMatrix ((I × a) × x)) :
    readoutK a x i * M * (readoutK a x i)ᴴ = oracleBlock M i i := by
  unfold readoutK
  rw [Matrix.one_submatrix_mul, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    Matrix.mul_submatrix_one]
  rfl

private theorem readoutK_trace (M : CMatrix ((I × a) × x)) :
    (∑ i, (readoutK a x i * M * (readoutK a x i)ᴴ).trace) = M.trace := by
  simp only [readoutK_map, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, oracleBlock]

private def readoutInstrument (I a x : Type) [Fintype I] [DecidableEq I]
    [Fintype a] [DecidableEq a] [Fintype x] [DecidableEq x] :
    FiniteInstrument ((I × a) × x) (a × x) I where
  branch i := MatrixMap.ofKraus (fun _ : Unit ↦ readoutK a x i)
  branchTraceNonincreasingCP i := by
    refine ⟨MatrixMap.ofKraus_isCompletelyPositive _, ?_⟩
    intro M hM
    have ht := congrArg Complex.re (readoutK_trace M)
    rw [Complex.re_sum] at ht
    rw [← ht]
    simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique,
      Finset.sum_singleton]
    exact Finset.single_le_sum
      (fun j _ ↦ (hM.mul_mul_conjTranspose_same (readoutK a x j)).trace_nonneg.1)
      (Finset.mem_univ i)
  total := {
    map := MatrixMap.ofKraus (readoutK (I := I) a x)
    completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
    mapsPositive := MatrixMap.ofKraus_mapsPositive _
    tracePreserving := by
      intro M
      change (∑ i, readoutK a x i * M * (readoutK a x i)ᴴ).trace = M.trace
      rw [Matrix.trace_sum, readoutK_trace] }
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro M
    simp [MatrixMap.ofKraus]

private theorem readout_branch (i : I) (M : CMatrix ((I × a) × x)) :
    (readoutInstrument I a x).branch i M = oracleBlock M i i := by
  simp [readoutInstrument, MatrixMap.ofKraus, readoutK_map]

private theorem readout_branch_bell (i : I) (k : ℕ) (M : CMatrix ((I × a) × b)) :
    ((readoutInstrument I a (BellHalf k)).prodIdRight (R := b × BellHalf k)).branch i
      ((appendBellResource k).map M) = (appendBellResource k).map (oracleBlock M i i) := by
  rw [FiniteInstrument.prodIdRight_branch]
  ext ⟨u,r⟩ ⟨v,s⟩
  rw [MatrixMap.kron_idChannel_apply_slice]
  erw [readout_branch]
  exact (appendBellResource_apply k M (((i,u.1),u.2),r) (((i,v.1),v.2),s)).trans
    (appendBellResource_apply k (oracleBlock M i i) (u,r) (v,s)).symm

/-- The cap is a maximum over outcomes. The address type may be empty. -/
theorem oracleReadout {k : ℕ} (F : I → Channel (a × b) (c × d))
    (hF : ∀ i, BellRealizable k (F i)) :
    ∃ C : Channel ((I × a) × b) (c × d), BellRealizable k C ∧
      ∀ M, C.map M = ∑ i, (F i).map (oracleBlock M i i) := by
  choose P hp hP using hF
  let D := readoutInstrument I a (BellHalf k)
  let T : MultiRoundLOCC ((I × a) × BellHalf k) (b × BellHalf k) c d :=
    .alice D (fun _ ↦ 0) P
  have ht : T.maxBellCost ≤ k := by
    change (Finset.univ.sup fun i ↦ 0 + (P i).maxBellCost) ≤ k
    exact Finset.sup_le fun i _ ↦ by simpa using hp i
  refine ⟨T.realization.comp (appendBellResource k), ⟨T, ht, fun _ ↦ rfl⟩, ?_⟩
  intro M
  change (instrumentChannel (D.prodIdRight (R := b × BellHalf k))
    (fun i ↦ (P i).realization)).map ((appendBellResource k).map M) = _
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold D
  rw [readout_branch_bell, hP i]

end
end Decoupling.LOCC

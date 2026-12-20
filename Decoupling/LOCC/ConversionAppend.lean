import Decoupling.LOCC.ConversionCoordinates

/-! # Pair marginals of concatenated, potentially correlated blocks -/

open QIT Decoupling.Converse

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n m : ℕ}

private abbrev joinBlocks (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (n m : ℕ) :=
  (swapFactorsEquiv (TensorPower a n) (TensorPower b n) (TensorPower a m)
    (TensorPower b m)).trans ((TensorPower.takeDropEquiv a n m).symm.prodCongr
      (TensorPower.takeDropEquiv b n m).symm)

private theorem read_left (i : Fin n)
    (z : (TensorPower a n × TensorPower b n) × (TensorPower a m × TensorPower b m)) :
    pairCoord (i.castAdd m) (joinBlocks a b n m z) = pairCoord i z.1 := by
  simp only [pairCoord, ← tensorPowerEquiv_takeDropEquiv_fst, joinBlocks,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rfl

private theorem read_right (i : Fin m)
    (z : (TensorPower a n × TensorPower b n) × (TensorPower a m × TensorPower b m)) :
    pairCoord (i.natAdd n) (joinBlocks a b n m z) = pairCoord i z.2 := by
  simp only [pairCoord, ← tensorPowerEquiv_takeDropEquiv_snd, joinBlocks,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rfl

private theorem write_left (i : Fin n) (v : a × b)
    (z : (TensorPower a n × TensorPower b n) × (TensorPower a m × TensorPower b m)) :
    pairWrite (i.castAdd m) (joinBlocks a b n m z) v =
      joinBlocks a b n m (pairWrite i z.1 v, z.2) := by
  apply pairCoord_ext
  intro j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [pairCoord_write, read_left, Fin.castAdd_inj]
  · simp only [pairCoord_write, read_right, show k.natAdd n ≠ i.castAdd m by
      intro h; have he := congrArg Fin.val h; change n + k.val = i.val at he; omega, ite_false]

private theorem write_right (i : Fin m) (v : a × b)
    (z : (TensorPower a n × TensorPower b n) × (TensorPower a m × TensorPower b m)) :
    pairWrite (i.natAdd n) (joinBlocks a b n m z) v =
      joinBlocks a b n m (z.1, pairWrite i z.2 v) := by
  apply pairCoord_ext
  intro j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [pairCoord_write, read_left, show k.castAdd m ≠ i.natAdd n by
      intro h; have he := congrArg Fin.val h; change k.val = n + i.val at he; omega, ite_false]
  · simp only [pairCoord_write, read_right, Fin.natAdd_inj]

variable (Ω : State ((TensorPower a n × TensorPower a m) × (TensorPower b n × TensorPower b m)))

/-- Observing an old position after appending a new block gives its original marginal. -/
theorem pairMarginal_append_left (i : Fin n) :
    pairMarginal a b (i.castAdd m) (Ω.reindex ((TensorPower.takeDropEquiv a n m).symm.prodCongr
        (TensorPower.takeDropEquiv b n m).symm)) =
      pairMarginal a b i (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalA := by
  apply State.ext
  ext u v
  rw [pairMarginal_coordinate, pairMarginal_coordinate, ← Equiv.sum_comp (joinBlocks a b n m)]
  simp only [read_left, write_left]
  simp only [State.reindex_matrix, Matrix.submatrix_apply,
    State.marginalA_matrix, partialTraceB, joinBlocks, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : pairCoord i z = u <;> simp [hz]

/-- The appended positions retain their marginals without a product assumption. -/
theorem pairMarginal_append_right (i : Fin m) :
    pairMarginal a b (i.natAdd n) (Ω.reindex ((TensorPower.takeDropEquiv a n m).symm.prodCongr
        (TensorPower.takeDropEquiv b n m).symm)) =
      pairMarginal a b i (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalB := by
  apply State.ext
  ext u v
  rw [pairMarginal_coordinate, pairMarginal_coordinate, ← Equiv.sum_comp (joinBlocks a b n m)]
  simp only [read_right, write_right]
  simp only [State.reindex_matrix, Matrix.submatrix_apply,
    State.marginalB_matrix, partialTraceA, joinBlocks, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : pairCoord i z = u <;> simp [hz]

/-- Concatenation preserves a common pairwise error bound even if both blocks
are correlated through a previously used catalyst. -/
theorem marginalError_append_le (σ : State (a × b))
    (Ω : State ((TensorPower a n × TensorPower a m) × (TensorPower b n × TensorPower b m)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : marginalError σ (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalA ≤ ε)
    (h₂ : marginalError σ (Ω.reindex (swapFactorsEquiv _ _ _ _).symm).marginalB ≤ ε) :
    marginalError σ (Ω.reindex ((TensorPower.takeDropEquiv a n m).symm.prodCongr
      (TensorPower.takeDropEquiv b n m).symm)) ≤ ε := by
  have hsingle {q : ℕ} (τ : State (TensorPower a q × TensorPower b q))
      (h : marginalError σ τ ≤ ε) (i : Fin q) :
      (pairMarginal a b i τ).traceNormDistance σ ≤ ε :=
    (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩).trans h
  unfold marginalError
  by_cases hn : Nonempty (Fin (n + m))
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    dsimp only
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · rw [pairMarginal_append_left]
      exact hsingle _ h₁ _
    · rw [pairMarginal_append_right]
      exact hsingle _ h₂ _
  · have hempty (f : Fin (n+m) → ℝ) : Set.range f = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨_, i, _⟩ ↦ hn ⟨i⟩
    rw [hempty, Real.sSup_empty]
    exact hε

end
end Decoupling.LOCC

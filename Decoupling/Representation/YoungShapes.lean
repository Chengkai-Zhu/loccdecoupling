import Decoupling.Representation.HighestWeight
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Young shapes and dominant weights

The number of nonempty rows is the length of column zero. Padding row lengths
by zero gives the dominant weight, including for the empty diagram.
-/

namespace Decoupling.Representation

/-- Young diagrams of size `n` with at most `r` nonempty rows. -/
def BoundedYoungDiagram (r n : ℕ) :=
  {Y : YoungDiagram // Y.card = n ∧ Y.colLen 0 ≤ r}

variable {r n : ℕ}

/-- Every cell of a diagram with at most `r` rows has row index below `r`. -/
theorem youngDiagram_row_lt {Y : YoungDiagram} (h : Y.colLen 0 ≤ r)
    {i j : ℕ} (hc : (i, j) ∈ Y) : i < r :=
  lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
    (Y.up_left_mem le_rfl (Nat.zero_le _) hc)) h

/-- Summing the first `r` row lengths includes every cell exactly once. -/
theorem youngDiagram_sum_rowLen (Y : YoungDiagram) (h : Y.colLen 0 ≤ r) :
    ∑ i : Fin r, Y.rowLen i = Y.card := by
  have hf : ∀ c ∈ Y.cells, c.1 ∈ Finset.range r :=
    fun _ hc ↦ Finset.mem_range.mpr (youngDiagram_row_lt h hc)
  rw [Fin.sum_univ_eq_sum_range Y.rowLen, YoungDiagram.card,
    Finset.card_eq_sum_card_fiberwise hf]
  exact Finset.sum_congr rfl fun _ _ ↦ Y.rowLen_eq_card

private def paddedRows (Y : BoundedYoungDiagram r n) : DominantWeight r n :=
  ⟨fun i ↦ ⟨Y.1.rowLen i, Nat.lt_succ_of_le (by
      rw [Y.1.rowLen_eq_card]
      apply le_trans _ Y.2.1.le
      exact Finset.card_le_card (Finset.filter_subset _ _))⟩,
    fun i j hij ↦ Y.1.rowLen_anti _ _ hij, (youngDiagram_sum_rowLen Y.1 Y.2.2).trans Y.2.1⟩

private def diagramOfWeight (p : DominantWeight r n) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn fun i ↦ (p.1 i : ℕ))
    (List.sortedGE_ofFn_iff.mpr fun i j hij ↦ p.2.1 i j hij)

private theorem diagramOfWeight_row (p : DominantWeight r n) (i : Fin r) :
    (diagramOfWeight p).rowLen i = (p.1 i : ℕ) := by
  unfold diagramOfWeight
  simpa using YoungDiagram.rowLen_ofRowLens
    (hw := List.sortedGE_ofFn_iff.mpr (show Antitone (fun j ↦ (p.1 j : ℕ))
      from fun j k hjk ↦ p.2.1 j k hjk)) ⟨i.val, by simp⟩

private theorem diagramOfWeight_bound (p : DominantWeight r n) :
    (diagramOfWeight p).colLen 0 ≤ r := by
  by_contra! h
  have hm := YoungDiagram.mem_iff_lt_colLen.mpr h
  simp [diagramOfWeight, YoungDiagram.mem_ofRowLens] at hm

private def boundedOfWeight (p : DominantWeight r n) : BoundedYoungDiagram r n :=
  ⟨diagramOfWeight p, by
    rw [← youngDiagram_sum_rowLen _ (diagramOfWeight_bound p)]
    simp only [diagramOfWeight_row, p.2.2], diagramOfWeight_bound p⟩

/-- Row lengths, padded to `r` coordinates, classify diagrams of size `n` with at most `r` rows. -/
def youngDiagramEquiv (r n : ℕ) : BoundedYoungDiagram r n ≃ DominantWeight r n where
  toFun := paddedRows
  invFun := boundedOfWeight
  left_inv Y := by
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i, j⟩
    by_cases hi : i < r
    · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
      exact iff_of_eq (congrArg (j < ·) (diagramOfWeight_row (paddedRows Y) ⟨i, hi⟩))
    · exact iff_of_false (fun h ↦ hi (youngDiagram_row_lt (boundedOfWeight (paddedRows Y)).2.2 h))
        (fun h ↦ hi (youngDiagram_row_lt Y.2.2 h))
  right_inv p := Subtype.ext (funext fun i ↦ Fin.ext (diagramOfWeight_row p i))

@[simp]
theorem youngDiagramEquiv_apply_val (Y : BoundedYoungDiagram r n) (i : Fin r) :
    ((youngDiagramEquiv r n Y).1 i : ℕ) = Y.1.rowLen i := rfl

@[simp]
theorem youngDiagramEquiv_symm_rowLen (p : DominantWeight r n) (i : Fin r) :
    ((youngDiagramEquiv r n).symm p).1.rowLen i = (p.1 i : ℕ) :=
  diagramOfWeight_row p i

/-- If `n ≤ r`, every diagram of size `n` has at most `r` rows. -/
def boundYoungDiagramEquiv (h : n ≤ r) :
    {Y : YoungDiagram // Y.card = n} ≃ BoundedYoungDiagram r n where
  toFun Y := ⟨Y.1, Y.2, by
    rw [Y.1.colLen_eq_card]
    apply le_trans _ h
    apply le_trans _ Y.2.le
    exact Finset.card_le_card (Finset.filter_subset _ _)⟩
  invFun Y := ⟨Y.1, Y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All Young diagrams of size `n` correspond to degree-`n` dominant weights in rank `n`. -/
def allYoungDiagramEquiv (n : ℕ) :
    {Y : YoungDiagram // Y.card = n} ≃ DominantWeight n n :=
  (boundYoungDiagramEquiv le_rfl).trans (youngDiagramEquiv n n)

@[simp]
theorem allYoungDiagramEquiv_apply_val (Y : {Y : YoungDiagram // Y.card = n}) (i : Fin n) :
    ((allYoungDiagramEquiv n Y).1 i : ℕ) = Y.1.rowLen i := rfl

@[simp]
theorem allYoungDiagramEquiv_symm_rowLen (p : DominantWeight n n) (i : Fin n) :
    ((allYoungDiagramEquiv n).symm p).1.rowLen i = (p.1 i : ℕ) :=
  diagramOfWeight_row p i

end Decoupling.Representation

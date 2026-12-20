import Decoupling.LOCC.AppendMatrix
import Decoupling.LOCC.FlagChoice

/-!
# Reference blocks of the flagged purification

The flagged purification carries the input flag string in a classical
reference register. This module proves that the `(x, y)` block of the output of
`id ⊗ R` on that purification is `R` applied to the cross matrix between the
flagged strings `x` and `y`, and that appending the Bell resource turns that
cross matrix into the cross matrix of the flagged inputs.
-/



open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Sum against a two-dimensional indicator. -/
private theorem sum_mul_indicator {r : Type} [Fintype r] [DecidableEq r] (x y : r)
    (f : r → r → ℂ) :
    (∑ i₀ : r, ∑ i₀' : r, f i₀ i₀' * (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0)) = f x y := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro i₀' _ hi'
      have h : ¬ (x = x ∧ y = i₀') := fun hc => hi' hc.2.symm
      rw [ite_eq_right h]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i₀ _ hi₀
    have hzero : ∀ i₀' : r,
        (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0) = 0 := fun i₀' =>
      ite_eq_right (fun hc => hi₀ hc.1.symm)
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every matrix is the sum of its entries times the matrix units. -/
theorem matrix_eq_sum_single {α : Type} [Fintype α] [DecidableEq α] (M : CMatrix α) :
    M = ∑ s, ∑ s', M s s' • Matrix.single s s' (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s' _ hs'
      have h : ¬ (i = i ∧ s' = j) := fun hc => hs' hc.2
      rw [ite_eq_right h]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    have h0 : ∀ s' : α, (if s = i ∧ s' = j then (1 : ℂ) else 0) = 0 := fun s' =>
      ite_eq_right (fun hc => hs hc.1)
    apply Finset.sum_eq_zero
    intro s' _
    rw [h0 s']
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The block of `id ⊗ R` at reference labels `x, y` is `R` applied to the
corresponding block of the input. -/
theorem kron_idChannel_apply_block {r d d' : Type} [Fintype r] [DecidableEq r] [Fintype d]
    [DecidableEq d] [Fintype d'] [DecidableEq d'] (R : MatrixMap d d') (ρ : CMatrix (Prod r d))
    (x y : r) (i i' : d') :
    MatrixMap.kron (Channel.idChannel r).map R ρ (x, i) (y, i') =
      (R (Matrix.of fun s s' => ρ (x, s) (y, s'))) i i' := by
  classical
  change (∑ j : d, ∑ j' : d, ∑ i₀ : r, ∑ i₀' : r, ρ (i₀, j) (i₀', j') *
      (Channel.idChannel r).map (Matrix.single i₀ i₀' (1 : ℂ)) x y *
      R (Matrix.single j j' (1 : ℂ)) i i') = _
  have hid : ∀ i₀ i₀' : r,
      (Channel.idChannel r).map (Matrix.single i₀ i₀' (1 : ℂ)) x y =
        (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0) := by
    intro i₀ i₀'
    simp [Channel.idChannel, MatrixMap.ofKraus, Matrix.single_apply, eq_comm]
  simp only [hid]
  have hj : ∀ j j' : d,
      (∑ i₀ : r, ∑ i₀' : r, ρ (i₀, j) (i₀', j') *
          (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0) *
          R (Matrix.single j j' (1 : ℂ)) i i') =
        ρ (x, j) (y, j') * R (Matrix.single j j' (1 : ℂ)) i i' := by
    intro j j'
    calc
      (∑ i₀ : r, ∑ i₀' : r, ρ (i₀, j) (i₀', j') *
          (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0) *
          R (Matrix.single j j' (1 : ℂ)) i i') =
          ∑ i₀ : r, ∑ i₀' : r, (ρ (i₀, j) (i₀', j') * R (Matrix.single j j' (1 : ℂ)) i i') *
            (if x = i₀ ∧ y = i₀' then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro i₀ _
        apply Finset.sum_congr rfl
        intro i₀' _
        ring
      _ = ρ (x, j) (y, j') * R (Matrix.single j j' (1 : ℂ)) i i' :=
        sum_mul_indicator x y (fun i₀ i₀' => ρ (i₀, j) (i₀', j') * R (Matrix.single j j' (1 : ℂ)) i i')
  simp only [hj]
  rw [matrix_eq_sum_single (Matrix.of fun s s' => ρ (x, s) (y, s'))]
  simp only [map_sum, map_smul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Entries of the flagged purification. -/
theorem flaggedPurification_state_matrix_apply (p : unitInterval) (n : ℕ)
    (q q' : (Fin n → Fin 2) × (QutritString n × QutritString n)) :
    (flaggedPurification p n).state.matrix q q' =
      ((flagRootWeight p q.1 : ℝ) : ℂ) * flaggedPureAmp n q.1 q.2 *
        star (((flagRootWeight p q'.1 : ℝ) : ℂ) * flaggedPureAmp n q'.1 q'.2) := by
  simp only [PureVector.state_matrix, rankOneMatrix_apply, flaggedPurification_amp]

/-- Cross matrix between two flagged strings. -/
def flagCrossMatrix (n : ℕ) (x y : Fin n → Fin 2) :
    CMatrix (Prod (QutritString n) (QutritString n)) :=
  crossMatrix (flaggedPureAmp n x) (flaggedPureAmp n y)

theorem kron_idChannel_apply_block_flagged {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : MatrixMap (Prod (QutritString n) (QutritString n)) d) (p : unitInterval)
    (x y : Fin n → Fin 2) (i i' : d) :
    MatrixMap.kron (Channel.idChannel (Fin n → Fin 2)).map R
        (flaggedPurification p n).state.matrix (x, i) (y, i') =
      (((flagRootWeight p x : ℝ) : ℂ) * star ((flagRootWeight p y : ℝ) : ℂ)) •
        (R (flagCrossMatrix n x y)) i i' := by
  have hblock : Matrix.of (fun s s' => (flaggedPurification p n).state.matrix (x, s) (y, s')) =
      (((flagRootWeight p x : ℝ) : ℂ) * star ((flagRootWeight p y : ℝ) : ℂ)) •
        flagCrossMatrix n x y := by
    ext s s'
    simp only [flaggedPurification_state_matrix_apply, flagCrossMatrix, crossMatrix_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul]
    ring
  exact (kron_idChannel_apply_block R (flaggedPurification p n).state.matrix x y i i').trans
    (by rw [hblock, map_smul]; rfl)

/-- Appending the Bell resource to a cross matrix of flagged strings gives the
cross matrix of the flagged inputs. -/
theorem appendBellResource_flagCrossMatrix (n b : ℕ) (x y : Fin n → Fin 2) :
    (appendBellResource (a := QutritString n) (b := QutritString n) b).map
        (flagCrossMatrix n x y) =
      crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n y b) := by
  ext a a'
  rw [appendBellResource_apply]
  simp only [flagCrossMatrix, crossMatrix_apply, rankOneMatrix_apply,
    bellResource_eq_bellPureVector, PureVector.state_matrix, star_mul, flaggedBellAmp]
  ring

end

end Decoupling.LOCC

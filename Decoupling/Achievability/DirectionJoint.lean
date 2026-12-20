/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.DirectionFourier

/-!
# The joint law in the occupied register and the retained sites

The first coordinate is the integer weight on the occupied register,
and the second is the ordinary count in the retained output. Summing
over their antidiagonals recovers the total count.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT QIT.TensorPower Decoupling.Flagged Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section
open DirectionFourier

variable {r s n h : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem omegaMat_pos (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) :
    (omegaMat r s h D C ω).PosSemidef := by
  unfold omegaMat
  dsimp only
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact ((Matrix.posSemidef_vecMulVec_self_star (fCoeff r (s+h) D)).kronecker ω.pos).submatrix
    (Equiv.prodAssoc (FIndex r (s+h) D) (Word r s) R)

theorem bidegMatHS_pos (s : ℕ) (v : UnitVec r) (j : ℕ) :
    (bidegMatHS r s (projMat v.1) j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (bidegMatHS r s (projMat v.1) j)
  rw [(bidegMatHS_isHermitian _ (projMat_isHermitian v.1) (projMat_idempotent v) j).eq,
    bidegMatHS_mul _ (projMat_idempotent v), ite_eq_left rfl] at h
  exact h

/-- Joint weight for `J = k` and `K = j` in the actual controlled state. -/
def jointWeight (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R))
    (v : UnitVec r) (k : ℤ) (j : Fin (s+1)) : ℝ :=
  (partialTraceB (omegaMat r s h D C ω) *
    Matrix.kronecker (genProjE r (s+h) s D C v k) (bidegMatHS r s (projMat v.1) j)).trace.re

theorem jointWeight_nonneg (h : ℕ) (D : Mat r) (C : PolarControl r)
    (ω : State (Word r s × R)) (v : UnitVec r) (k : ℤ) (j : Fin (s+1)) :
    0 ≤ jointWeight h D C ω v k j :=
  trace_mul_posSemidef_re_nonneg (partialTraceB_posSemidef (omegaMat_pos h D C ω))
    ((genProjE_pos D C v k).kronecker (bidegMatHS_pos s v j))

private theorem kron_sum_left {X Y ι : Type} (I : Finset ι) (f : ι → CMatrix X)
    (B : CMatrix Y) :
    ∑ i ∈ I, Matrix.kronecker (f i) B = Matrix.kronecker (∑ i ∈ I, f i) B := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kron_sum_right {X Y ι : Type} (I : Finset ι) (A : CMatrix X)
    (f : ι → CMatrix Y) :
    ∑ i ∈ I, Matrix.kronecker A (f i) = Matrix.kronecker A (∑ i ∈ I, f i) := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem sum_bideg_fin (s : ℕ) (v : UnitVec r) :
    (∑ j : Fin (s+1), bidegMatHS r s (projMat v.1) j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range, sum_bidegMatHS _ (projMat_idempotent v)]

/-- Summing the joint law over the retained count recovers the generator mass. -/
theorem jointWeight_J (h : ℕ) (D : Mat r) (C : PolarControl r)
    (ω : State (Word r s × R)) (v : UnitVec r) (k : ℤ) :
    ∑ j, jointWeight h D C ω v k j =
      (partialTraceB (partialTraceB (omegaMat r s h D C ω)) *
        genProjE r (s+h) s D C v k).trace.re := by
  unfold jointWeight
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, kron_sum_right, sum_bideg_fin,
    trace_mul_kronecker_one_right_eq_partialTraceB]

/-- Summing the joint law over the generator recovers the bare retained test. -/
theorem jointWeight_K (h : ℕ) (D : Mat r) (C : PolarControl r)
    (ω : State (Word r s × R)) (v : UnitVec r) (j : Fin (s+1)) :
    ∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), jointWeight h D C ω v k j =
      (partialTraceA (partialTraceB (omegaMat r s h D C ω)) *
        bidegMatHS r s (projMat v.1) j).trace.re := by
  unfold jointWeight
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, kron_sum_left, sum_genProjE,
    ← partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right]

/-- The total-count effect is precisely the Fourier transform of the
joint shift. This uses the bare retained count, with no backwards
transport of individual site projections. -/
theorem total_count_effect (n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) (i : ℕ) :
    let m := n+s+1
    (∑ j : Fin (s+1), Matrix.kronecker (genProjE r n s D C v ((i:ℤ)-j))
      (bidegMatHS r s (projMat v.1) j)) =
      (m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, phase m i l •
        Matrix.kronecker (shiftMatE r n s D C (expUnitary v (angle m l)))
          (diagUnitaryMatrix r s (expUnitary v (angle m l))) := by
  let m := n+s+1
  let A (l : ℕ) := shiftMatE r n s D C (expUnitary v (angle m l))
  let B := bidegMatHS r s (projMat v.1)
  let V (l : ℕ) := diagUnitaryMatrix r s (expUnitary v (angle m l))
  have hV (l : ℕ) : V l = ∑ j : Fin (s+1),
      Complex.exp (angle m l * Complex.I) ^ (j:ℕ) • B j := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j => Complex.exp (angle m l * Complex.I)^j • B j)]
    exact diagUnitaryMatrix_expUnitary s v _
  change (∑ j : Fin (s+1), Matrix.kronecker
    ((m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, phase m ((i:ℤ)-j) l • A l) (B j)) =
      (m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, phase m i l • Matrix.kronecker (A l) (V l)
  ext x y
  simp only [hV, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, phase_sub]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- The antidiagonal of count `i` has exactly the binomial mass. -/
theorem jointWeight_N (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) (i : Fin (s+h+1)) :
    ∑ j : Fin (s+1), jointWeight h D C ω v ((i:ℤ)-j) j =
      binomialWeight (s+h) (pv D v.1) i := by
  let m := s+h+s+1
  let Ω := omegaMat r s h D C ω
  let V (l : ℕ) := expUnitary v (angle m l)
  let U (l : ℕ) := Matrix.kronecker (shiftMatE r (s+h) s D C (V l)) (diagUnitaryMatrix r s (V l))
  have hU (l : ℕ) : (partialTraceB Ω * U l).trace =
      (1 - (pv D v.1 : ℂ) + (pv D v.1 : ℂ) * Complex.exp (angle m l * Complex.I))^(s+h) := by
    rw [← trace_mul_kronecker_one_right_eq_partialTraceB, Matrix.trace_mul_comm]
    exact total_characteristic hr hh hs D hD htr C ω hω v _
  unfold jointWeight
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, total_count_effect]
  change (partialTraceB Ω * ((m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, phase m i l • U l)).trace.re = _
  rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hU]
  rw [binomial_inversion (by omega : s+h < m) (by omega : (i:ℕ) ≤ s+h), Complex.ofReal_re]

/-- The joint law on the full rectangular window is normalized. -/
theorem jointWeight_sum (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) :
    ∑ j, ∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ), jointWeight h D C ω v k j = 1 := by
  simp_rw [jointWeight_K]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_bideg_fin, Matrix.mul_one,
    partialTraceA_trace, partialTraceB_trace, ← partialTraceA_trace,
    traceEXs_eq_omegaR hr hh hs D hD htr C ω hω, ω.marginalB.trace_eq_one, Complex.one_re]

private theorem shift_count_le {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (n : ℕ) (j : Fin (s+1)) :
    ∑ i : Fin (n+1), f ((i:ℤ)-j) ≤ ∑ k ∈ Finset.Icc (-(s:ℤ)) n, f k := by
  let g (i : Fin (n+1)) := (i:ℤ) - j
  have hg : Function.Injective g := by
    intro i i' he
    unfold g at he
    omega
  rw [← Finset.sum_image hg.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hf k)
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  rw [Finset.mem_Icc]
  unfold g
  omega

/-- No probability is lost by restricting to `0 ≤ J + K ≤ n`: both
the original rectangle and the smaller strip already have mass one. -/
theorem shift_count_eq {w : ℤ → Fin (s+1) → ℝ} (hw : ∀ k j, 0 ≤ w k j)
    (hfull : ∑ j, ∑ k ∈ Finset.Icc (-(s:ℤ)) n, w k j = 1)
    (hstrip : ∑ i : Fin (n+1), ∑ j : Fin (s+1), w ((i:ℤ)-j) j = 1)
    (j : Fin (s+1)) {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (hle : ∀ k, f k ≤ w k j) :
    ∑ i : Fin (n+1), f ((i:ℤ)-j) = ∑ k ∈ Finset.Icc (-(s:ℤ)) n, f k := by
  rw [Finset.sum_comm] at hstrip
  have he := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun j _ => shift_count_le (fun k => hw k j) n j)).mp
    (hstrip.trans hfull.symm) j (Finset.mem_univ _)
  have hdiff := shift_count_le (f := fun k => w k j - f k)
    (fun k => sub_nonneg.mpr (hle k)) n j
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, he] at hdiff
  exact le_antisymm (shift_count_le hf n j) (by linarith)

end

end Decoupling.Achievability

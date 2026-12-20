import Decoupling.LOCC.GateSimulationInvolution
import Decoupling.LOCC.SignCorrectionStage

/-!
Regression checks for the Hermitian-involution expansion: the public
interface, the building blocks on concrete contractions, and the main theorem
on a concrete one-term instance on two qubits.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker

open QIT

namespace Decoupling.LOCC

#check unitary_hermPart_antiHermPart_contraction
#check exists_involutionExpansion_of_contraction
#check hermitianPart_kronecker_identity
#check kronecker_involutionExpansion
#check exists_involutionExpansion

/-- The Hermitian and anti-Hermitian parts of a unitary are Hermitian
contractions, restated verbatim. -/
example {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    (hermPart U).IsHermitian ∧ -(1 : CMatrix s) ≤ hermPart U ∧ hermPart U ≤ 1 ∧
      (antiHermPart U).IsHermitian ∧ -(1 : CMatrix s) ≤ antiHermPart U ∧
      antiHermPart U ≤ 1 :=
  unitary_hermPart_antiHermPart_contraction s U hU

/-- A concrete contraction: `K = ½·𝕀` on two qubits expands in Hermitian
involutions with total absolute coefficient at most one. -/
example :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix (Fin 2)),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
      ((1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) = ∑ i, (lam i : ℂ) • P i) ∧
      ∑ i, |lam i| ≤ 1 := by
  have hK : ((1 / 2 : ℂ) • (1 : CMatrix (Fin 2))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hpsd : ∀ c : ℂ, 0 ≤ c → (c • (1 : CMatrix (Fin 2))).PosSemidef := by
    intro c hc
    have hd : c • (1 : CMatrix (Fin 2)) = Matrix.diagonal (fun _ => c) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hd]
    exact Matrix.PosSemidef.diagonal (fun _ => hc)
  have hlo : -(1 : CMatrix (Fin 2)) ≤ (1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) := by
    rw [Matrix.le_iff]
    have h : (1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) - (-1) = (3 / 2 : ℂ) • (1 : CMatrix (Fin 2)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    rw [h]
    exact hpsd (3 / 2) (by rw [Complex.le_def]; norm_num)
  have hhi : (1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) ≤ 1 := by
    rw [Matrix.le_iff]
    have h : (1 : CMatrix (Fin 2)) - (1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) =
        (1 / 2 : ℂ) • (1 : CMatrix (Fin 2)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [h]
    exact hpsd (1 / 2) (by rw [Complex.le_def]; norm_num)
  exact exists_involutionExpansion_of_contraction (Fin 2) ((1 / 2 : ℂ) • (1 : CMatrix (Fin 2)))
    hK hlo hhi

/-- The main theorem, restated verbatim. -/
example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (D : ℕ) (coef : Fin D → ℝ) (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b)
    (hUA : ∀ j, UA j ∈ Matrix.unitaryGroup a ℂ)
    (hUB : ∀ j, UB j ∈ Matrix.unitaryGroup b ℂ)
    (H : CMatrix (a × b)) (hH : H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j))
    (hHerm : H.IsHermitian) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (A : Fin m → CMatrix a) (B : Fin m → CMatrix b),
      (∀ i, (A i).IsHermitian ∧ A i * A i = 1 ∧ (B i).IsHermitian ∧ B i * B i = 1) ∧
      H = ∑ i, (c i : ℂ) • Matrix.kronecker (A i) (B i) ∧
      ∑ i, |c i| ≤ 2 * ∑ j, |coef j| :=
  exists_involutionExpansion a b D coef UA UB hUA hUB H hH hHerm

/-- A concrete one-term instance on two qubits: `H = ½ (𝕀 ⊗ 𝕀)`. -/
example :
    ∃ (m : ℕ) (c : Fin m → ℝ) (A : Fin m → CMatrix (Fin 2)) (B : Fin m → CMatrix (Fin 2)),
      (∀ i, (A i).IsHermitian ∧ A i * A i = 1 ∧ (B i).IsHermitian ∧ B i * B i = 1) ∧
      ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2)) =
        ∑ i, (c i : ℂ) • Matrix.kronecker (A i) (B i)) ∧
      ∑ i, |c i| ≤ 2 * ∑ _j : Fin 1, |(1 / 2 : ℝ)| := by
  refine exists_involutionExpansion (Fin 2) (Fin 2) 1 (fun _ => 1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2))) ?_ ?_
  · simp
  · have hk : (Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2))).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hk.eq]
    simp

end Decoupling.LOCC

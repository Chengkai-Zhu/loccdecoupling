import Decoupling.LOCC.RepairOracleGridLayout
import Decoupling.LOCC.RepairOracleColumn

/-! Multilinearity in the two grid layouts. Row labels and address
outcomes remain separate. The outcome distribution may depend on the
entire input word in a column. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}
variable {I : Type} [Fintype I]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem oracleGridBlocks_mix {m l : ℕ} (e : Fin m × Fin l ≃ Fin n)
    (w : Fin m → I → ℝ) (Y : Fin m → I → CMatrix (TensorPower a l × TensorPower b l)) :
    oracleGridBlocks e (fun i ↦ ∑ s, (w i s : ℂ) • Y i s) =
      ∑ z : Fin m → I, ((∏ i, w i (z i) : ℝ) : ℂ) •
        oracleGridBlocks e (fun i ↦ Y i (z i)) := by
  ext u v
  simp only [oracleGridBlocks, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem oracleRows_expand (ρ σ : State (a × b)) (B : ℕ) (w : I → ℝ)
    (x : I → Fin q → Fin 2) :
    oracleRowTensor (fun _ : Fin B ↦ ∑ s, (w s : ℂ) • (reliabilityString ρ σ q (x s)).matrix) =
      ∑ z : Fin B → I, ((∏ j, w (z j) : ℝ) : ℂ) •
        (reliabilityString ρ σ (q*B) (oracleGridWord (fun j ↦ x (z j)))).matrix := by
  rw [oracleRowTensor, oracleGridBlocks_mix _ (fun _ ↦ w)
    (fun _ s ↦ (reliabilityString ρ σ q (x s)).matrix)]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg (_ • ·)
    (oracleRowTensor_string ρ σ (fun j ↦ x (z j)))

def oracleNewWord (hB : 0 < B) (x : Fin B → Fin q → Fin 2)
    (z : Fin q → Option (Fin B)) : Fin (q*B) → Fin 2 :=
  oracleGridWord (fun j i ↦ oracleUpdatedWord hB (fun k ↦ x k i) (z i) j)

theorem oracleNewWord_zero (hB : 0 < B) {x : Fin B → Fin q → Fin 2}
    (h : ¬ oracleCollision x) (z : Fin q → Option (Fin B)) : oracleNewWord hB x z = 0 := by
  funext t
  simp only [oracleNewWord, oracleGridWord, oracleUpdatedWord, oracleNoCollision h, ite_true]
  rfl

def oracleAddressWeight (w : (Fin B → Fin 2) → Option (Fin B) → ℝ)
    (x : Fin B → Fin q → Fin 2) (z : Fin q → Option (Fin B)) : ℝ :=
  ∏ i, w (fun j ↦ x j i) (z i)

theorem oracleAddressWeight_sum {w : (Fin B → Fin 2) → Option (Fin B) → ℝ}
    (hw : ∀ y, ∑ i, w y i = 1) (x : Fin B → Fin q → Fin 2) :
    ∑ z, oracleAddressWeight w x z = 1 := by
  unfold oracleAddressWeight
  rw [← Fintype.prod_sum (fun i k ↦ w (fun j ↦ x j i) k)]
  simp only [hw, Finset.prod_const_one]

theorem oracleColumns_expand (ρ σ : State (a × b)) (hB : 0 < B)
    (w : (Fin B → Fin 2) → Option (Fin B) → ℝ) (x : Fin B → Fin q → Fin 2) :
    oracleGridTensor (fun i ↦ ∑ s, (w (fun j ↦ x j i) s : ℂ) •
      (reliabilityString ρ σ B (oracleUpdatedWord hB (fun j ↦ x j i) s)).matrix) =
    ∑ z, (oracleAddressWeight w x z : ℂ) •
      (reliabilityString ρ σ (q*B) (oracleNewWord hB x z)).matrix := by
  rw [oracleGridTensor, oracleGridBlocks_mix _ (fun i s ↦ w (fun j ↦ x j i) s)
    (fun i s ↦ (reliabilityString ρ σ B (oracleUpdatedWord hB (fun j ↦ x j i) s)).matrix)]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg ((oracleAddressWeight w x z : ℂ) • ·)
    (oracleGridTensor_string ρ σ (fun j i ↦ oracleUpdatedWord hB (fun k ↦ x k i) (z i) j))

end
end Decoupling.LOCC

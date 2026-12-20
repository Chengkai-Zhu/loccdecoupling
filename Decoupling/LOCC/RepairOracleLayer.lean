import Decoupling.LOCC.RepairOracleEnsemble
import Decoupling.LOCC.RepairOracleGrid
import Decoupling.LOCC.RepairOracleBlock

/-! One physical layer. Independent copies of the previous block form
the rows. The search and replacement protocols act down the columns. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}

private theorem oracleConditionalTail (hB : 0 < B) (w : (Fin B → Fin 2) → Option (Fin B) → ℝ)
    (hw0 : ∀ y i, 0 ≤ w y i) (hw : ∀ y, ∑ i, w y i = 1)
    (x : Fin B → Fin q → Fin 2) {r : ℝ} (hr : 0 ≤ r) [Decidable (oracleCollision x)] :
    (∑ z, if oracleNewWord hB x z ≠ 0 then r * oracleAddressWeight w x z else 0) ≤
      if oracleCollision x then r else 0 := by
  split
  · calc
      _ ≤ ∑ z, r * oracleAddressWeight w x z := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        split
        · exact le_rfl
        exact mul_nonneg hr (Finset.prod_nonneg fun _ _ ↦ hw0 _ _)
      _ = r := by rw [← Finset.mul_sum,oracleAddressWeight_sum hw,mul_one]
  · rename_i h
    simp [oracleNewWord_zero hB h]

theorem OracleLaw.layer {Z : CMatrix (TensorPower a q × TensorPower b q)}
    (hz : OracleLaw ρ σ q p Z) (hB : 0 < B)
    (G : Channel (TensorPower a (q*B) × TensorPower b (q*B))
      (TensorPower a (q*B) × TensorPower b (q*B)))
    (w : (Fin B → Fin 2) → Option (Fin B) → ℝ)
    (hw0 : ∀ y i, 0 ≤ w y i) (hw : ∀ y, ∑ i, w y i = 1)
    (hg : ∀ x : Fin B → Fin q → Fin 2,
      G.map (reliabilityString ρ σ (q*B) (oracleGridWord x)).matrix =
        ∑ z, (oracleAddressWeight w x z : ℂ) •
          (reliabilityString ρ σ (q*B) (oracleNewWord hB x z)).matrix) :
    OracleLaw ρ σ (q*B) ((B:ℝ)^2 * p^2) (G.map (oracleRowTensor (fun _ : Fin B ↦ Z))) := by
  classical
  obtain ⟨I,hI,v,f,hv0,hv,ht,hZ⟩ := hz
  let rows (u : Fin B → I) := fun j ↦ f (u j)
  let weight (u : Fin B → I) := ∏ j, v (u j)
  have hu0 (u) : 0 ≤ weight u := Finset.prod_nonneg fun _ _ ↦ hv0 _
  refine ⟨(Fin B → I) × (Fin q → Option (Fin B)), inferInstance,
    fun uz ↦ weight uz.1 * oracleAddressWeight w (rows uz.1) uz.2,
    fun uz ↦ oracleNewWord hB (rows uz.1) uz.2, ?_, ?_, ?_, ?_⟩
  · exact fun uz ↦ mul_nonneg (hu0 _) (Finset.prod_nonneg fun _ _ ↦ hw0 _ _)
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, oracleAddressWeight_sum hw, mul_one, weight]
    rw [← Fintype.prod_sum (fun _ : Fin B ↦ v)]
    simp only [hv, Finset.prod_const_one]
  · rw [Fintype.sum_prod_type]
    apply le_trans _ (oracleCollision_bound v f hv0 hv ht B)
    exact Finset.sum_le_sum fun u _ ↦ oracleConditionalTail hB w hw0 hw (rows u) (hu0 u)
  · rw [hZ,oracleRows_expand, map_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [map_smul, hg, Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_smul, Complex.ofReal_mul]

theorem oracleLayer (ρ σ : State (a × b)) {P : CMatrix (a × b)}
    (hp : P.IsHermitian) (hi : P * P = P) (hρ : P * ρ.matrix = ρ.matrix)
    (hσ : P * σ.matrix = 0) (μ : State (a × b)) (q B : ℕ) (p r : ℝ)
    (hB : 0 < B) (h : OracleBlock ρ σ μ q p r) :
    OracleBlock ρ σ μ (q*B) ((B:ℝ)^2*p^2) (r+(oracleStepBudget a b B : ℝ)/B) := by
  obtain ⟨k,F,hk,hF,hz⟩ := h
  obtain ⟨A,hA,ha⟩ := oracleRows μ q B k F hF
  obtain ⟨C,w,hC,hw0,hw,hc⟩ := oracleColumn ρ σ hp hi hρ hσ hB
  obtain ⟨G,hG,hg⟩ := oracleGrid ρ σ q B (oracleStepBudget a b B) C hC
  refine ⟨_,G.comp A,?_,hA.thenChannel hG,?_⟩
  · push_cast
    have hb : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    calc
      _ ≤ r*q*B + (q:ℝ)*oracleStepBudget a b B :=
        add_le_add (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)) le_rfl
      _ = _ := by field_simp
  · change OracleLaw _ _ _ _ (G.map (A.map _))
    rw [ha]
    apply hz.layer hB G w hw0 hw
    intro x
    rw [hg]
    simp_rw [hc]
    exact oracleColumns_expand ρ σ hB w x

end
end Decoupling.LOCC

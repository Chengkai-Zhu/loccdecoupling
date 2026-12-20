import Decoupling.LOCC.RepairOracleCollision

/-! A finite ensemble of error words. Its labels need not be distinct.
The tail is the probability of any error in the entire word. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}

def OracleLaw (ρ σ : State (a × b)) (n : ℕ) (p : ℝ)
    (Z : CMatrix (TensorPower a n × TensorPower b n)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → Fin n → Fin 2),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, if x i ≠ 0 then w i else 0) ≤ p ∧
    Z = ∑ i, (w i : ℂ) • (reliabilityString ρ σ n (x i)).matrix

theorem oracleZeroWord (ρ σ : State (a × b)) (n : ℕ) :
    reliabilityString ρ σ n 0 = ρ.tensorPowerBipartite n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reliabilityString]
    change bipartiteProd (if (0 : Fin 2) = 1 then σ else ρ) (reliabilityString ρ σ n 0) = _
    rw [ite_eq_right (by decide), ih]
    rfl

theorem OracleLaw.start (ρ σ : State (a × b)) (p : unitInterval) :
    OracleLaw ρ σ 1 p ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite 1).matrix := by
  refine ⟨Fin 2,inferInstance,fun i ↦ if i = 1 then (p : ℝ) else 1 - p,fun i _ ↦ i,
    fun i ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only
    split
    · exact p.2.1
    exact sub_nonneg.mpr p.2.2
  · simp [Fin.sum_univ_two]
  · have hh : (fun _ : Fin 1 ↦ (1 : Fin 2)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h 0)
    simp [Fin.sum_univ_two, hh, show (fun _ : Fin 1 ↦ (0 : Fin 2)) = 0 from rfl]
  · rw [Fin.sum_univ_two]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, reliabilityString, ite_true,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)]
    change (convexMix _ _ _ ρ σ).matrix (i.1.1,i.2.1) (j.1.1,j.2.1) * 1 =
      _ * (ρ.matrix (i.1.1,i.2.1) (j.1.1,j.2.1) * 1) +
      _ * (σ.matrix (i.1.1,i.2.1) (j.1.1,j.2.1) * 1)
    simp [convexMix]

theorem OracleLaw.error {Z : CMatrix (TensorPower a n × TensorPower b n)}
    (h : OracleLaw ρ σ n p Z) :
    traceNorm (Z - (ρ.tensorPowerBipartite n).matrix) ≤ 2 * p := by
  obtain ⟨I,hI,w,x,hw0,hw,ht,rfl⟩ := h
  let τ := ρ.tensorPowerBipartite n
  have he : τ.matrix = ∑ i, (w i : ℂ) • τ.matrix := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_smul]
  change traceNorm (_ - τ.matrix) ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 2 by norm_num))
  rw [he, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← smul_sub, traceNorm_real_smul_eq (hw0 i)]
  split
  · rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (State.traceNormDistance_le_two _ _) (hw0 i)
  · rename_i hz
    rw [not_ne_iff.mp hz, oracleZeroWord]
    simp [τ]

end
end Decoupling.LOCC

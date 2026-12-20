import Decoupling.LOCC.ExactReplacement
import Decoupling.LOCC.SchmidtRankOverlap
import QIT.States.Purification.PureGeometry

/-!
# Regression examples for exact replacement and the Schmidt number

Concrete evaluations of the Schmidt number (`SN = 1` for a product pure state,
`SN = 2` for the maximally entangled two-qubit state), plus the main
zero-error budget formulas.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

namespace ExactReplacementExamples

noncomputable section

/-- The computational basis pure state on a qubit. -/
def basisPureVector (i : Fin 2) : PureVector (Fin 2) where
  amp := fun j => if j = i then (1 : ℂ) else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    fin_cases i <;> simp [dotProduct]

/-- A pure product state on two qubits has Schmidt number one. -/
theorem schmidtNumber_prod_pure_eq_one (ψ φ : PureVector (Fin 2)) :
    schmidtNumber (ψ.prod φ).state = 1 := by
  apply le_antisymm
  · apply schmidtNumber_le_of_schmidtClass
    have hrank : schmidtRank (ψ.prod φ).amp ≤ 1 := by
      have h := schmidtRank_product_le_one (a := Fin 2) (b := Fin 2) ψ.amp φ.amp
      have hfun : (ψ.prod φ).amp =
          fun x : Prod (Fin 2) (Fin 2) => ψ.amp x.1 * φ.amp x.2 := rfl
      rw [hfun]
      exact h
    have h := SchmidtClass.smul_rankOne 1 (1 : ℝ) (ψ.prod φ).amp (by norm_num) hrank
    simpa [PureVector.state_matrix] using h
  · exact one_le_schmidtNumber _

/-- Regression: `|01⟩` has Schmidt number one. -/
example : schmidtNumber ((basisPureVector 0).prod (basisPureVector 1)).state = 1 :=
  schmidtNumber_prod_pure_eq_one _ _

private lemma overlapSq_self_eq_one {a : Type} [Fintype a] [DecidableEq a]
    (Ψ : PureVector a) : Ψ.overlapSq Ψ = 1 := by
  rw [PureVector.overlapSq_eq_normSq]
  have h : Ψ.overlap Ψ = 1 := by
    rw [PureVector.overlap_eq_sum, ← Ψ.trace_rankOne_eq_one]
    simp only [Matrix.trace, Matrix.diag, rankOneMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  simp

private lemma finrank_amplitudeMatrix_eq_schmidtRank {a : Type} [Fintype a] [DecidableEq a]
    (Ψ : PureVector (Prod a a)) :
    (Module.finrank ℂ (LinearMap.range Ψ.amplitudeMatrix.toEuclideanLin) : ℝ) =
      (schmidtRank Ψ.amp : ℝ) := by
  have hmat : Ψ.amplitudeMatrix = schmidtCoeff Ψ.amp := by
    ext i j
    simp [PureVector.amplitudeMatrix_apply, schmidtCoeff]
  rw [hmat, schmidtRank]

private lemma not_schmidtClass_one_maximallyEntangled :
    ¬ SchmidtClass 1 (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix := by
  intro hclass
  let Φ : PureVector (Prod (Fin 2) (Fin 2)) :=
    PureVector.maximallyEntangled (Equiv.refl (Fin 2))
  let σ : State (Prod (Fin 2) (Fin 2)) :=
    State.maximallyEntangled (Equiv.refl (Fin 2))
  have hσmat : σ.matrix = rankOneMatrix Φ.amp := rfl
  obtain ⟨m, p, ψ, hp, hψrank, hσ⟩ :=
    (schmidtClass_iff_pureDecomposition σ).mp (by exact hclass)
  have hterm_trace : ∀ i : Fin m, (p i • (ψ i).state.matrix).trace = (p i : ℂ) := by
    intro i
    rw [real_smul_cMatrix, Matrix.trace_smul, (ψ i).state.trace_eq_one, smul_eq_mul, mul_one]
  have hpsum : (∑ i : Fin m, p i) = 1 := by
    have htr := congrArg Matrix.trace hσ
    rw [σ.trace_eq_one, Matrix.trace_sum] at htr
    simp_rw [hterm_trace] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  have hrec : ∀ i : Fin m,
      (rankOneMatrix Φ.amp * (ψ i).state.matrix).trace.re = Φ.overlapSq (ψ i) := by
    intro i
    rw [PureVector.state_matrix]
    exact PureVector.rankOneMatrix_mul_trace_re_eq_overlapSq Φ (ψ i)
  have hbound : ∀ i : Fin m, Φ.overlapSq (ψ i) ≤ 1 / 2 := by
    intro i
    have hfin : (Module.finrank ℂ
        (LinearMap.range (ψ i).amplitudeMatrix.toEuclideanLin) : ℝ) ≤ 1 := by
      rw [finrank_amplitudeMatrix_eq_schmidtRank]
      exact_mod_cast hψrank i
    have h := maximallyEntangled_overlapSq_le_of_rankBound (ψ i) hfin
    have h' : (PureVector.maximallyEntangled (Equiv.refl (Fin 2))).overlapSq (ψ i) ≤
        1 / 2 := by
      have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
      rw [hcard] at h
      simpa using h
    simpa [Φ] using h'
  have hleft : (rankOneMatrix Φ.amp * σ.matrix).trace.re = 1 := by
    rw [hσmat, PureVector.rankOneMatrix_mul_trace_re_eq_overlapSq Φ Φ]
    exact overlapSq_self_eq_one Φ
  have hright : (rankOneMatrix Φ.amp *
      (∑ i : Fin m, p i • (ψ i).state.matrix)).trace.re =
      ∑ i : Fin m, p i * Φ.overlapSq (ψ i) := by
    rw [show rankOneMatrix Φ.amp *
          (∑ i : Fin m, p i • (ψ i).state.matrix) =
        ∑ i : Fin m, rankOneMatrix Φ.amp * (p i • (ψ i).state.matrix) from
      Matrix.mul_sum Finset.univ (fun i => p i • (ψ i).state.matrix) (rankOneMatrix Φ.amp)]
    rw [Matrix.trace_sum]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (rankOneMatrix Φ.amp * (p i • (ψ i).state.matrix)).trace =
        (p i : ℂ) * (rankOneMatrix Φ.amp * (ψ i).state.matrix).trace := by
      rw [Matrix.mul_smul, real_smul_cMatrix, Matrix.trace_smul, smul_eq_mul]
    rw [h1]
    have h2 : ((p i : ℂ) * (rankOneMatrix Φ.amp * (ψ i).state.matrix).trace).re =
        p i * (rankOneMatrix Φ.amp * (ψ i).state.matrix).trace.re := by
      simp [Complex.mul_re]
    rw [h2, hrec i]
  have hcontr : (1 : ℝ) = ∑ i : Fin m, p i * Φ.overlapSq (ψ i) := by
    calc
      (1 : ℝ) = (rankOneMatrix Φ.amp * σ.matrix).trace.re := hleft.symm
      _ = (rankOneMatrix Φ.amp *
            (∑ i : Fin m, p i • (ψ i).state.matrix)).trace.re := by rw [← hσ]
      _ = ∑ i : Fin m, p i * Φ.overlapSq (ψ i) := hright
  have hle : (∑ i : Fin m, p i * Φ.overlapSq (ψ i)) ≤
      ∑ i : Fin m, p i * (1 / 2) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hbound i) (hp i)
  have hhalf : (∑ i : Fin m, p i * (1 / 2)) = 1 / 2 := by
    rw [← Finset.sum_mul, hpsum]
    norm_num
  linarith

/-- The two-qubit maximally entangled state has Schmidt number two. -/
theorem schmidtNumber_maximallyEntangled_fin2 :
    schmidtNumber (State.maximallyEntangled (Equiv.refl (Fin 2))) = 2 := by
  let σ : State (Prod (Fin 2) (Fin 2)) :=
    State.maximallyEntangled (Equiv.refl (Fin 2))
  apply le_antisymm
  · apply schmidtNumber_le_of_schmidtClass
    apply posSemidef_mem_schmidtClass σ.pos
    simp
  · change (2 : ℕ) ≤ schmidtNumber σ
    by_contra hnot
    have hle1 : schmidtNumber σ ≤ 1 := by omega
    have hclass : SchmidtClass 1 σ.matrix :=
      (schmidtNumber_le_iff (σ := σ) (D := 1)).mp hle1
    exact not_schmidtClass_one_maximallyEntangled (by simpa [σ] using hclass)

/-- Regression: `⌈log₂ 1⌉ = 0` and `⌈log₂ 2⌉ = 1`. -/
example : ceilLog2 1 = 0 := ceilLog2_one
example : ceilLog2 2 = 1 := ceilLog2_two

#print axioms Decoupling.LOCC.schmidtNumber
#print axioms Decoupling.LOCC.schmidtNumber_realization_applyState_le
#print axioms Decoupling.LOCC.effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero
#print axioms Decoupling.LOCC.schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero
#print axioms Decoupling.LOCC.exists_compressedTeleportationProtocol
#print axioms Decoupling.LOCC.exactBellBudget_eq_ceilLog2_schmidtNumber
#print axioms Decoupling.LOCC.ExactReplacementExamples.schmidtNumber_maximallyEntangled_fin2

end

end ExactReplacementExamples

end Decoupling.LOCC

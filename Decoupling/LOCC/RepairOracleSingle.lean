import Decoupling.LOCC.RepairOracleSearch
import Decoupling.LOCC.RepairOracleReadout
import Decoupling.LOCC.RepairOracleReplace

/-! One search followed by one conditional replacement. With zero or one
bad position this repairs the entire word exactly. The zero-error case
also pays for a replacement, so the budget does not depend on the word. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n : ℕ} {P : CMatrix (a × b)}
open RepairGrover

private theorem oracleZeroString (ρ σ : State (a × b)) (x : Fin n → Fin 2)
    (hx : ∀ i, x i ≠ 1) :
    reliabilityString ρ σ n x = ρ.tensorPowerBipartite n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reliabilityString, ite_eq_right (hx 0), ih _ (fun i ↦ hx i.succ)]
    rfl

private theorem oracleClear (ρ σ : State (a × b)) (x : Fin n → Fin 2)
    (i : Fin n) (hx : ∀ j, x j = 1 → j = i) :
    reliabilityString ρ σ n (Function.update x i 0) = ρ.tensorPowerBipartite n := by
  apply oracleZeroString
  intro j
  by_cases h : j = i
  · simp [h]
  · rw [Function.update_of_ne h]
    exact fun he ↦ h (hx j he)

private theorem oracleSingletonSum {I X : Type} [Fintype I] [DecidableEq I]
    (i : I) (F : I → CMatrix X) :
    (∑ j, rankOneMatrix (Pi.single i (1 : ℂ)) j j • F j) = F i := by
  rw [Finset.sum_eq_single i]
  · simp [rankOneMatrix, Matrix.vecMulVec_apply]
  · intro j _ h
    simp [rankOneMatrix, Matrix.vecMulVec_apply, Pi.single_eq_of_ne h]
  · simp

theorem repairOracle_single (hn : 0 < n) (ρ : State (a × b))
    (hp : P.IsHermitian) (hi : P * P = P) (hρ : P * ρ.matrix = ρ.matrix) :
    ∃ C : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (iterations n 1 * repairOracleBudget b n + repairTeleportationCost a b) C ∧
      ∀ σ : State (a × b), P * σ.matrix = 0 → ∀ x : Fin n → Fin 2, bellFlagCount x ≤ 1 →
        C.applyState (reliabilityString ρ σ n x) = ρ.tensorPowerBipartite n := by
  have hb : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  let ψ := initial (Fin n) 1 Nat.one_pos hb
  obtain ⟨A,hA,ha⟩ := (search_uses Nat.one_pos hb).strings hn hp hi ψ
  choose F hF hf using fun i : Option (Fin n) ↦ repairOracleReplace ρ (repairOracleSite hn i)
  obtain ⟨D,hD,hd⟩ := oracleReadout F hF
  refine ⟨D.comp A, by simpa using hA.thenChannel hD, ?_⟩
  intro σ hσ x hx
  apply State.ext
  let Z := (reliabilityString ρ σ n x).matrix
  change D.map (A.map Z) = _
  rw [hd]
  unfold Z
  simp only [ha ρ σ hρ hσ x, map_smul, hf]
  change (repairMarked x).card ≤ 1 at hx
  rcases Nat.eq_zero_or_pos (repairMarked x).card with hz | hpos
  · have hem := Finset.card_eq_zero.mp hz
    have hh (i : Option (Fin n)) := oracleClear ρ σ x (repairOracleSite hn i)
      (fun j hj ↦ False.elim (by
        have h : j ∈ repairMarked x := by simp [repairMarked, hj]
        simp [hem] at h))
    simp only [hh, hem, ψ, search_empty]
    rw [← Finset.sum_smul]
    change (rankOneMatrix ψ.amp).trace • _ = _
    rw [ψ.trace_rankOne_eq_one, one_smul]
  · obtain ⟨i,he⟩ := Finset.card_eq_one.mp (le_antisymm hx hpos)
    have hg := oracleClear ρ σ x i (fun j hj ↦ by
      have hm : j ∈ repairMarked x := by simp [repairMarked,hj]
      simpa [he] using hm)
    rw [he]
    unfold ψ
    simp only [search_singleton]
    rw [oracleSingletonSum, repairOracleSite_some, hg]

end
end Decoupling.LOCC

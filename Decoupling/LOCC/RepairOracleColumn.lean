import Decoupling.LOCC.RepairOracleLaw

/-! The single-search channel as a stochastic update on every word,
including all inputs beyond its promise. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}
open RepairGrover

private theorem oracleUpdatedZero (x : Fin n → Fin 2) (i : Fin n)
    (h : ∀ j, x j = 1 → j = i) : Function.update x i 0 = 0 := by
  funext j
  by_cases he : j = i
  · simp [he]
  rw [Function.update_of_ne he]
  have h' : x j ≠ 1 := fun hx ↦ he (h j hx)
  change x j = 0
  omega

/-- Labels with zero address weight may be assigned the corrected word. -/
def oracleUpdatedWord (hn : 0 < n) (x : Fin n → Fin 2) (i : Option (Fin n)) : Fin n → Fin 2 :=
  if bellFlagCount x ≤ 1 then 0 else Function.update x (repairOracleSite hn i) 0

private theorem update_weighted (hn : 0 < n) (x : Fin n → Fin 2) (i : Option (Fin n))
    (hb : 1 ≤ Fintype.card (Fin n)) (ρ σ : State (a × b)) :
    let v := search Nat.one_pos hb (repairMarked x) *ᵥ (initial (Fin n) 1 Nat.one_pos hb).amp
    rankOneMatrix v i i • (reliabilityString ρ σ n (Function.update x (repairOracleSite hn i) 0)).matrix =
      (Complex.normSq (v i) : ℂ) • (reliabilityString ρ σ n (oracleUpdatedWord hn x i)).matrix := by
  intro v
  have hd : rankOneMatrix v i i = (Complex.normSq (v i) : ℂ) := by
    change v i * star (v i) = _
    rw [Complex.star_def, Complex.mul_conj]
  rw [hd, oracleUpdatedWord]
  split
  · rename_i hx
    change (repairMarked x).card ≤ 1 at hx
    rcases Nat.eq_zero_or_pos (repairMarked x).card with hz | hpos
    · have hem := Finset.card_eq_zero.mp hz
      rw [oracleUpdatedZero x (repairOracleSite hn i) (fun j hj ↦ False.elim (by
        have hm : j ∈ repairMarked x := by simp [repairMarked,hj]
        simp [hem] at hm))]
    obtain ⟨j,he⟩ := Finset.card_eq_one.mp (le_antisymm hx hpos)
    by_cases hi : i = some j
    · subst i
      rw [repairOracleSite_some, oracleUpdatedZero x j (fun l hl ↦ by
        have hm : l ∈ repairMarked x := by simp [repairMarked,hl]
        simpa [he] using hm)]
    have hv : v i = 0 := by
      unfold v
      rw [he,search_singleton,Pi.single_eq_of_ne hi]
    simp [hv]
  rfl

theorem oracleColumn (ρ σ : State (a × b)) {P : CMatrix (a × b)}
    (hp : P.IsHermitian) (hi : P*P = P) (hρ : P*ρ.matrix = ρ.matrix)
    (hσ : P*σ.matrix = 0) (hn : 0 < n) :
    ∃ (C : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
      (w : (Fin n → Fin 2) → Option (Fin n) → ℝ),
      BellRealizable (iterations n 1 * repairOracleBudget b n + repairTeleportationCost a b) C ∧
      (∀ x i, 0 ≤ w x i) ∧ (∀ x, ∑ i, w x i = 1) ∧
      ∀ x, C.map (reliabilityString ρ σ n x).matrix =
        ∑ i, (w x i : ℂ) • (reliabilityString ρ σ n (oracleUpdatedWord hn x i)).matrix := by
  have hb : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  let ψ := initial (Fin n) 1 Nat.one_pos hb
  obtain ⟨A,hA,ha⟩ := (search_uses Nat.one_pos hb).strings hn hp hi ψ
  choose F hF hf using fun i : Option (Fin n) ↦ repairOracleReplace ρ (repairOracleSite hn i)
  obtain ⟨D,hD,hd⟩ := oracleReadout F hF
  let w (x : Fin n → Fin 2) (i : Option (Fin n)) :=
    Complex.normSq ((search Nat.one_pos hb (repairMarked x) *ᵥ ψ.amp) i)
  have hout (x : Fin n → Fin 2) :
      (D.comp A).map (reliabilityString ρ σ n x).matrix =
        ∑ i, (w x i : ℂ) • (reliabilityString ρ σ n (oracleUpdatedWord hn x i)).matrix := by
    change D.map (A.map _) = _
    rw [hd]
    simp only [ha ρ σ hρ hσ x, map_smul, hf]
    exact Finset.sum_congr rfl fun i _ ↦ update_weighted hn x i hb ρ σ
  refine ⟨D.comp A,w,by simpa using hA.thenChannel hD,fun _ _ ↦ Complex.normSq_nonneg _,?_,hout⟩
  intro x
  have ht := (D.comp A).tracePreserving (reliabilityString ρ σ n x).matrix
  rw [hout, Matrix.trace_sum] at ht
  simpa only [Matrix.trace_smul, State.trace_eq_one, smul_eq_mul, mul_one, ← Complex.ofReal_sum,
    Complex.ofReal_eq_one] using ht

end
end Decoupling.LOCC

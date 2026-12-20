import Decoupling.LOCC.RepairOracleCircuit
import Decoupling.LOCC.RepairOracleOutput
import Decoupling.LOCC.RepairOraclePrepare

/-! Alice initializes the address locally and runs a query circuit.
The action on each classical pattern leaves its data in place. -/
open scoped ComplexOrder
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n : ℕ} {P : CMatrix (a × b)}

theorem RepairGrover.Uses.initialize {q : ℕ} {F : Finset (Fin n) → CMatrix (Option (Fin n))}
    (h : RepairGrover.Uses q F) (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (ψ : PureVector (Option (Fin n))) :
    ∃ C : Channel (TensorPower a n × TensorPower b n)
        ((Option (Fin n) × TensorPower a n) × TensorPower b n),
      BellRealizable (q * repairOracleBudget b n) C ∧
      ∀ (x : Fin n → Fin 2) (Z : CMatrix (TensorPower a n × TensorPower b n)),
        Z.IsHermitian → repairPattern P x * Z = Z → ∀ i j,
        oracleBlock (C.map Z) i j = rankOneMatrix (F (repairMarked x) *ᵥ ψ.amp) i j • Z := by
  obtain ⟨M,hM,hc,ha⟩ := h.physical hn hp hi
  refine ⟨(unitaryChannel M hM).comp (oraclePrepare _ _ ψ.state), ?_, ?_⟩
  · simpa only [Nat.zero_add] using (oraclePrepare_realizable _ _ ψ.state).thenChannel hc
  intro x Z hz he i j
  change oracleBlock ((unitaryChannel M hM).map ((oraclePrepare _ _ ψ.state).map Z)) i j = _
  rw [unitaryChannel_map, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
  exact (ha x).conj he hz (oraclePrepare_map ψ.state Z) i j

theorem RepairGrover.Uses.strings {q : ℕ} {F : Finset (Fin n) → CMatrix (Option (Fin n))}
    (h : RepairGrover.Uses q F) (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (ψ : PureVector (Option (Fin n))) :
    ∃ C : Channel (TensorPower a n × TensorPower b n)
        ((Option (Fin n) × TensorPower a n) × TensorPower b n),
      BellRealizable (q * repairOracleBudget b n) C ∧
      ∀ ρ σ : State (a × b), P * ρ.matrix = ρ.matrix → P * σ.matrix = 0 →
      ∀ (x : Fin n → Fin 2) i j,
        oracleBlock (C.map (reliabilityString ρ σ n x).matrix) i j =
          rankOneMatrix (F (repairMarked x) *ᵥ ψ.amp) i j • (reliabilityString ρ σ n x).matrix := by
  obtain ⟨C,hC,hz⟩ := h.initialize hn hp hi ψ
  exact ⟨C,hC,fun ρ σ hρ hσ x ↦ hz x _ (reliabilityString ρ σ n x).pos.isHermitian
    (by simpa only [ite_true] using repairPattern_string ρ σ P hρ hσ x x)⟩

open RepairGrover

/-- The number of marked sites is an input to the design. The sites
themselves are unknown. The same protocol works on all matching words. -/
theorem repairOracle_search {t : ℕ} (ht : 0 < t) (hb : t ≤ n)
    (hp : P.IsHermitian) (hi : P * P = P) :
    ∃ C : Channel (TensorPower a n × TensorPower b n)
        ((Option (Fin n) × TensorPower a n) × TensorPower b n),
      BellRealizable (iterations n t * repairOracleBudget b n) C ∧
      ∀ ρ σ : State (a × b), P * ρ.matrix = ρ.matrix → P * σ.matrix = 0 →
      ∀ (x : Fin n → Fin 2), (repairMarked x).card = t → ∀ i j,
        oracleBlock (C.map (reliabilityString ρ σ n x).matrix) i j =
          rankOneMatrix (markedAmp (repairMarked x) t) i j • (reliabilityString ρ σ n x).matrix := by
  have hB : t ≤ Fintype.card (Fin n) := by simpa using hb
  obtain ⟨C,hC,he⟩ := (search_uses ht hB).strings (ht.trans_le hb) hp hi
    (initial (Fin n) t ht hB)
  refine ⟨C, by simpa using hC, ?_⟩
  intro ρ σ hρ hσ x hx i j
  rw [he ρ σ hρ hσ x, search_exact ht hB _ hx]

end
end Decoupling.LOCC

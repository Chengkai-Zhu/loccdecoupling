import Decoupling.LOCC.RepairReadoutQueryCircuit
import Decoupling.LOCC.RepairReadoutRun

/-!
# Physical verification of a search result

One phase query on a one-site region reads the candidate bit. Verification
preserves the matrix blocks with equal bits and removes the other blocks.
-/

open QIT Matrix
open Decoupling.LOCC.RepairGrover

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n : ℕ} {P : CMatrix (a × b)}

private def verifyInput : PureVector (Option (Fin 1)) where
  amp := Pi.single none 1
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct, Fintype.sum_option]
    simp

private def verifyBit : Option (Fin 1) → Fin 2
  | none => 0
  | some _ => 1

private theorem verifyBlocks {X : Type} (x y : Fin n → Fin 2) (i : Fin n) (W : Fin 2 → CMatrix X) :
    (∑ j, ((checkAddress (0 : Fin 1) (repairMarked (x ∘ fun _ ↦ i)) *ᵥ verifyInput.amp) j *
      star ((checkAddress (0 : Fin 1) (repairMarked (y ∘ fun _ ↦ i)) *ᵥ verifyInput.amp) j)) •
      W (verifyBit j)) = if x i = y i then W (x i) else 0 := by
  simp only [verifyInput, checkAddress_exact, Fintype.sum_option, Fintype.sum_unique,
    Fin.default_eq_zero, repairMarked, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply]
  generalize x i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> norm_num [verifyBit, Pi.single_apply]

/-- Alice can verify the bit at any chosen address at cost independent of
the size of the data register. The identity applies to all cross terms. -/
theorem repairReadoutVerify (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P) (i : Fin n)
    {k : ℕ} (F : Fin 2 → Channel (TensorPower a n × TensorPower b n)
      (TensorPower a n × TensorPower b n)) (hF : ∀ r, BellRealizable k (F r)) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (repairOracleBudget b 1 + k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ →
        G.map Z = if x i = y i then (F (x i)).map Z else 0 := by
  obtain ⟨G, hG, h⟩ := (checkAddress_uses (0 : Fin 1)).runRegion hn hp hi (fun _ ↦ i)
    verifyInput (fun j ↦ F (verifyBit j)) (fun j ↦ hF (verifyBit j))
  refine ⟨G, by simpa only [one_mul] using hG, ?_⟩
  intro x y Z hx hy
  exact (h x y Z hx hy).trans (verifyBlocks x y i (fun r ↦ (F r).map Z))

end
end Decoupling.LOCC

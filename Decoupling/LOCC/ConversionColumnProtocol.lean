import Decoupling.LOCC.ConversionColumnLayout

/-! Physical LOCC version of the column lemma. Only ideal comparison
states need the promised marginal of the decoupling protocol. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

variable {q N : ℕ}

theorem singleColumn (ω : State (TensorPower a 1 × TensorPower b 1)) :
    ConversionStep 0 0 ω (pairMarginal a b 0 ω) := by
  apply ConversionStep.layout (Equiv.prodPUnit a) (Equiv.prodPUnit b)
  apply State.ext
  ext u v
  rw [← rowParts_head]
  change _ = ∑ z : PUnit × PUnit, ω.matrix ((u.1,z.1),(u.2,z.2)) ((v.1,z.1),(v.2,z.2))
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rfl

/-- A fixed physical decoupler is used once on each of the first q−1 columns.
The same tree and error bound work at every stage, with no product assumption
on the individual rows. -/
theorem conversionColumnProtocol (μ : State (a × b))
    (P : MultiRoundLOCC (TensorPower a N × BellHalf k) (TensorPower b N × BellHalf k)
      (TensorPower a N) (TensorPower b N)) {ε : ℝ}
    (hp : protocolError k P (μ.tensorPowerBipartite N) ≤ ε)
    (hq : 1 ≤ q) (ω : State (TensorPower a q × TensorPower b q))
    (hw : ∀ i : Fin q, pairMarginal a b i ω = μ) :
    ConversionStep ((q-1)*k) (((q-1 : ℕ) : ℝ)*ε)
      (ω.tensorPowerBipartite N) (μ.tensorPowerBipartite (q*N)) := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := (singleColumn ω).copies N
    rw [hw 0] at h
    rw [one_mul]
    simpa using h
  | succ q hq ih =>
    have hs := ConversionStep.separate (groupedRows ω N) P
      (by rw [groupedRows_head, hw 0]) hp
    rw [groupedRows_tail] at hs
    have ht := ih (rowParts ω).marginalA (fun i ↦ (rowParts_tail ω i).trans (hw i.succ))
    have h := ConversionStep.before _ _ (groupedRows_layout ω N)
      (hs.trans (ht.idle (μ.tensorPowerBipartite N)))
    have h' := h.after _ _ (bipartiteProd_join μ (q*N) N)
    rw [Nat.succ_mul, Nat.add_sub_cancel]
    rw [show k + (q-1)*k = q*k by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq],
        show ε + ((q-1 : ℕ) : ℝ)*ε = (q : ℝ)*ε by
          rw [Nat.cast_sub hq]; push_cast; ring] at h'
    exact h'

/-- The constants are chosen before the row length, joint row state and
repetition count. The conclusion includes a tree with a pathwise cap. -/
theorem conversionColumns_of_eqFree (μ : State (a × b)) (hf : eqFree μ) :
    ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ q N h : ℕ, 1 ≤ q → 1 ≤ h → h ≤ N →
      ∀ ω : State (TensorPower a q × TensorPower b q),
      (∀ i : Fin q, pairMarginal a b i ω = μ) →
      ConversionStep ((q-1)*K*h)
        (((q-1 : ℕ) : ℝ)*C*Real.exp (-c*(h : ℝ)^2/N))
        (ω.tensorPowerBipartite N) (μ.tensorPowerBipartite (q*N)) := by
  obtain ⟨K, C, c, hC, hc, hs⟩ := hf
  refine ⟨K, C, c, hC, hc, ?_⟩
  intro q N h hq hh hn ω hw
  obtain ⟨P, hp⟩ := hs N h hh hn
  rw [Nat.mul_assoc, mul_assoc]
  exact conversionColumnProtocol μ P hp hq ω hw

end
end Decoupling.LOCC

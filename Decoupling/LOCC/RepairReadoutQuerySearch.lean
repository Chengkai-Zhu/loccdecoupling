import Decoupling.LOCC.RepairReadoutQuery
import Decoupling.LOCC.RepairReadoutStep

/-!
# Searching a region while retaining previously verified bits

One exact search targets a singleton in the set of outstanding marks.
The subsequent verification is unconditional. Even when several marks
remain, the record can only grow by a correct bit. All branches use the
same continuation budget.
-/

open QIT Matrix
open Decoupling.LOCC.RepairGrover

namespace Decoupling.LOCC
noncomputable section

variable {n B : ℕ}

private def difference (f : Fin B → Fin n) (r x : Fin n → Fin 2) :=
  (repairMarked (x ∘ f) \ repairMarked (r ∘ f)) ∪
  (repairMarked (r ∘ f) \ repairMarked (x ∘ f))

private theorem difference_mem (f : Fin B → Fin n) (r x : Fin n → Fin 2) (i : Fin B) :
    i ∈ difference f r x ↔ r (f i) ≠ x (f i) := by
  simp only [difference, Finset.mem_union, Finset.mem_sdiff, repairMarked, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply]
  omega

private theorem searchStep (hB : 0 < B) (hb : 1 ≤ Fintype.card (Fin B))
    (f : Fin B → Fin n) {r x : Fin n → Fin 2} (hr : r ≤ x) (j : Option (Fin B))
    (hj : (search Nat.one_pos hb (difference f r x) *ᵥ
      (initial (Fin B) 1 Nat.one_pos hb).amp) j ≠ 0) :
    ReadoutStep f r x
      (Function.update r (f (repairOracleSite hB j)) (x (f (repairOracleSite hB j)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases he : i = f (repairOracleSite hB j)
    · subst i
      rw [Function.update_self]
      exact hr _
    rw [Function.update_of_ne he]
  · intro i
    by_cases he : i = f (repairOracleSite hB j)
    · subst i
      rw [Function.update_self]
    rw [Function.update_of_ne he]
    exact hr _
  · intro hunique i
    by_cases he : f i = f (repairOracleSite hB j)
    · rw [he, Function.update_self]
    rw [Function.update_of_ne he]
    by_contra hne
    have hs : difference f r x = {i} := by
      ext k
      rw [difference_mem, Finset.mem_singleton]
      exact ⟨fun hk ↦ hunique k i hk hne, fun hk ↦ hk.symm ▸ hne⟩
    have hji : j ≠ some i := by
      rintro rfl
      exact he rfl
    rw [hs, search_singleton, Pi.single_eq_of_ne hji] at hj
    exact hj rfl

private theorem amplitudeSum {I : Type} [Fintype I] [DecidableEq I]
    {U : CMatrix I} (hu : U ∈ Matrix.unitaryGroup I ℂ) (ψ : PureVector I) :
    ∑ j, (U *ᵥ ψ.amp) j * star ((U *ᵥ ψ.amp) j) = 1 := by
  change (rankOneMatrix (U *ᵥ ψ.amp)).trace = 1
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  exact ψ.trace_rankOne_eq_one

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {P : CMatrix (a × b)}

/-- Run the verified search against an arbitrary record and an arbitrary
family of continuations. The universal implication on continuations is
enough even for a coherence between distinct sectors. -/
theorem readoutSearch (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    {B : ℕ} (hB : 0 < B) (f : Fin B → Fin n) (r : Fin n → Fin 2) {k : ℕ}
    (F : (Fin n → Fin 2) → Channel (TensorPower a n × TensorPower b n)
      (TensorPower a n × TensorPower b n)) (hF : ∀ s, BellRealizable k (F s)) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable ((iterations B 1 * repairOracleBudget b B + repairOracleBudget b 1) + k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z W : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ → r ≤ x → r ≤ y →
        (x = y ∨ W = 0) →
        (∀ s, ReadoutStep f r x s → ReadoutStep f r y s → (F s).map Z = W) → G.map Z = W := by
  have hb : 1 ≤ Fintype.card (Fin B) := by rw [Fintype.card_fin]; exact hB
  let addr (j : Option (Fin B)) := f (repairOracleSite hB j)
  let ψ := initial (Fin B) 1 Nat.one_pos hb
  let v (x : Fin n → Fin 2) := search Nat.one_pos hb (difference f r x) *ᵥ ψ.amp
  choose D hD hd using fun j : Option (Fin B) ↦
    repairReadoutVerify hn hp hi (addr j) (fun z ↦ F (Function.update r (addr j) z))
      (fun z ↦ hF _)
  obtain ⟨G, hG, h⟩ := ((search_uses Nat.one_pos hb).cancel
    (repairMarked (r ∘ f))).runRegion hn hp hi f ψ D hD
  refine ⟨G, by simpa only [Fintype.card_fin, Nat.add_assoc] using hG, ?_⟩
  intro x y Z W hx hy hr hs hw hc
  rw [h x y Z hx hy]
  calc
    _ = ∑ j, (v x j * star (v y j)) • W := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (v x j * star (v y j)) • (D j).map Z = _
      by_cases hj : v x j = 0
      · simp [hj]
      by_cases hk : v y j = 0
      · simp [hk]
      rw [hd j x y Z hx hy]
      by_cases he : x (addr j) = y (addr j)
      · rw [ite_eq_left he]
        have h₁ := searchStep hB hb f hr j hj
        have h₂ := searchStep hB hb f hs j hk
        change ReadoutStep f r y (Function.update r (addr j) (y (addr j))) at h₂
        rw [← he] at h₂
        rw [hc _ h₁ h₂]
      · have hz := hw.resolve_left (fun hxy ↦ he (congrFun hxy _))
        rw [ite_eq_right he, hz]
    _ = W := by
      rw [← Finset.sum_smul]
      rcases hw with hxy | hz
      · subst y
        have hsum : ∑ j, v x j * star (v x j) = 1 :=
          amplitudeSum (search_unitary Nat.one_pos hb (difference f r x)) ψ
        rw [hsum, one_smul]
      rw [hz, smul_zero]

end
end Decoupling.LOCC

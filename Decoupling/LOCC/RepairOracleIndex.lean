import QIT.Util.TensorPower
import Mathlib.Algebra.BigOperators.Fin

/-! # Coherent extraction of one query site

The address selects a factor, preserving the order of all other factors.
The idle address uses the first site, so both the forward map and its inverse
have the same register types at every address.
-/
open QIT
namespace Decoupling.LOCC
noncomputable section

variable {n : ℕ} {a : Type}

/-- The idle address selects a physical site as well, on which the query acts trivially. -/
def repairOracleSite (hn : 0 < n) (q : Option (Fin n)) : Fin n :=
  q.getD ⟨0, hn⟩

@[simp] theorem repairOracleSite_some (hn : 0 < n) (i : Fin n) :
    repairOracleSite hn (some i) = i := rfl

@[simp] theorem repairOracleSite_none (hn : 0 < n) :
    repairOracleSite hn none = ⟨0, hn⟩ := rfl

/-- Original position of a site in the remaining register. -/
def repairOracleRest {n : ℕ} (i : Fin n) (j : Fin (n-1)) : Fin n := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact i.succAbove j

theorem repairOracleRest_ne (i : Fin n) (j : Fin (n-1)) : repairOracleRest i j ≠ i := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Fin.succAbove_ne _ _

theorem repairOracleRest_injective (i : Fin n) : Function.Injective (repairOracleRest i) := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Fin.succAbove_right_injective

theorem repairOracleRest_exists {i k : Fin n} (h : k ≠ i) :
    ∃ j, repairOracleRest i j = k := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Fin.exists_succAbove_eq h

theorem repairOracleRest_prod {M : Type*} [CommMonoid M] (f : Fin n → M) (i : Fin n) :
    ∏ j, f j = f i * ∏ j, f (repairOracleRest i j) := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Fin.prod_univ_succAbove f i

/-- Extract site i after the remaining tensor factors. -/
def repairOraclePick (a : Type) {n : ℕ} (i : Fin n) :
    TensorPower a n ≃ TensorPower a (n-1) × a := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    exact ((tensorPowerEquiv (m+1)).trans (Fin.insertNthEquiv (fun _ ↦ a) i).symm).trans
      ((Equiv.prodComm a (Fin m → a)).trans ((tensorPowerEquiv m).symm.prodCongr (Equiv.refl a)))

@[simp] theorem repairOraclePick_snd (i : Fin n) (x : TensorPower a n) :
    (repairOraclePick a i x).2 = tensorPowerEquiv n x i := by
  cases n with
  | zero => exact i.elim0
  | succ m => rfl

@[simp] theorem repairOraclePick_fst (i : Fin n) (x : TensorPower a n) (j : Fin (n-1)) :
    tensorPowerEquiv (n-1) (repairOraclePick a i x).1 j =
      tensorPowerEquiv n x (repairOracleRest i j) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    change tensorPowerEquiv m ((tensorPowerEquiv m).symm
      (Fin.removeNth i (tensorPowerEquiv (m+1) x))) j = _
    rw [Equiv.apply_symm_apply]
    rfl

@[simp] theorem repairOraclePick_symm_site (i : Fin n) (x : TensorPower a (n-1) × a) :
    tensorPowerEquiv n ((repairOraclePick a i).symm x) i = x.2 := by
  rw [← repairOraclePick_snd, Equiv.apply_symm_apply]

@[simp] theorem repairOraclePick_symm_rest (i : Fin n) (x : TensorPower a (n-1) × a)
    (j : Fin (n-1)) :
    tensorPowerEquiv n ((repairOraclePick a i).symm x) (repairOracleRest i j) =
      tensorPowerEquiv (n-1) x.1 j := by
  rw [← repairOraclePick_fst, Equiv.apply_symm_apply]

theorem repairOraclePick_fst_eq_iff (i : Fin n) (x y : TensorPower a n) :
    (repairOraclePick a i x).1 = (repairOraclePick a i y).1 ↔
      ∀ j : Fin n, j ≠ i → tensorPowerEquiv n x j = tensorPowerEquiv n y j := by
  constructor
  · intro he j hj
    obtain ⟨k, rfl⟩ := repairOracleRest_exists hj
    rw [← repairOraclePick_fst, ← repairOraclePick_fst, he]
  · intro h
    apply (tensorPowerEquiv (n-1)).injective
    funext j
    rw [repairOraclePick_fst, repairOraclePick_fst]
    exact h _ (repairOracleRest_ne i j)

theorem repairOraclePick_replace (i : Fin n) (x : TensorPower a n) (v : a) :
    tensorPowerEquiv n ((repairOraclePick a i).symm ((repairOraclePick a i x).1, v)) =
      Function.update (tensorPowerEquiv n x) i v := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · rw [Function.update_of_ne hj]
    obtain ⟨k, rfl⟩ := repairOracleRest_exists hj
    rw [repairOraclePick_symm_rest, repairOraclePick_fst]

/-- Address-controlled extraction, with the address retained coherently. -/
def repairOracleIndex (a : Type) {n : ℕ} (hn : 0 < n) :
    (Option (Fin n) × TensorPower a n) ≃ (Option (Fin n) × (TensorPower a (n-1) × a)) where
  toFun z := (z.1, repairOraclePick a (repairOracleSite hn z.1) z.2)
  invFun z := (z.1, (repairOraclePick a (repairOracleSite hn z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

@[simp] theorem repairOracleIndex_apply (hn : 0 < n) (z : Option (Fin n) × TensorPower a n) :
    repairOracleIndex a hn z = (z.1, repairOraclePick a (repairOracleSite hn z.1) z.2) := rfl

@[simp] theorem repairOracleIndex_symm_apply (hn : 0 < n)
    (z : Option (Fin n) × (TensorPower a (n-1) × a)) :
    (repairOracleIndex a hn).symm z =
      (z.1, (repairOraclePick a (repairOracleSite hn z.1)).symm z.2) := rfl

end
end Decoupling.LOCC

import Decoupling.LOCC.RepairReadoutPlan
import Decoupling.LOCC.RepairReadoutQuerySearch
import Decoupling.LOCC.RepairCascadeScheduleMass

/-! Deterministic recovery on the recursively defined good sectors. A
truthful partial record can be passed through arbitrarily many levels. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

variable {g : ℝ}

def readoutSearchCost (b : Type) [Fintype b] (B : ℕ) : ℕ :=
  RepairGrover.iterations B 1 * repairOracleBudget b B + repairOracleBudget b 1

private theorem keepEntry {x r s : Fin n → Fin 2} (hrs : r ≤ s) (hs : s ≤ x)
    (i : Fin n) (h : r i = x i) : s i = x i :=
  le_antisymm (hs i) (h ▸ hrs i : x i ≤ s i)

/-- Resolve a region whenever the current information leaves at most
one of its marks undiscovered. -/
theorem readoutPlan_region (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (hB : 0 < B) (f : Fin B → Fin n)
    (A : (Fin n → Fin 2) → (Fin n → Fin 2) → Prop) (T : (Fin n → Fin 2) → Prop)
    (ha : ∀ x r, A x r → T x → ∀ i j, r (f i) ≠ x (f i) → r (f j) ≠ x (f j) → i = j) :
    ReadoutPlan P (readoutSearchCost b B) A (fun x s ↦ T x → ∀ i, s (f i) = x (f i)) := by
  intro r k F hF
  obtain ⟨G,hG,hg⟩ := readoutSearch hn hp hi hB f r F hF
  refine ⟨G,hG,?_⟩
  intro x y Z W hz hw rx ry ax ay hxy hf
  refine hg x y Z W hz hw rx ry hxy ?_
  intro s sx sy
  exact hf s sx.1 sx.2.1 sy.2.1 (fun h ↦ sx.2.2 (ha x r ax h)) (fun h ↦ sy.2.2 (ha y r ay h))

/-- First read each row recursively, then search down each column. If
all but one row were good, every column has at most one outstanding mark. -/
theorem readoutPlan_block (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (S : RepairCascadeSchedule (readoutSearchCost b) g) (i : ℕ) (e : Fin (S.m i) → Fin n) :
    ReadoutPlan P (S.c i) (fun _ _ ↦ True)
      (fun x s ↦ CascadeGood S i (x ∘ e) → ∀ j, s (e j) = x (e j)) := by
  induction i with
  | zero =>
    rw [S.c_zero]
    refine ReadoutPlan.trivial ?_
    intro x r hr _ hx j
    have hj : x (e j) = 0 := congrFun (show x ∘ e = 0 from hx) j
    exact le_antisymm (hr _) (by rw [hj]; exact Fin.zero_le _)
  | succ i ih =>
    let u (j : Fin (S.B i)) (t : Fin (S.m i)) := e (cascadeIndex S i (j,t))
    let row (j : Fin (S.B i)) (x s : Fin n → Fin 2) :=
      CascadeGood S i (x ∘ u j) → ∀ t, s (u j t) = x (u j t)
    let T (x : Fin n → Fin 2) := CascadeGood S (i+1) (x ∘ e)
    let col (t : Fin (S.m i)) (x s : Fin n → Fin 2) :=
      T x → ∀ j, s (u j t) = x (u j t)
    have hrow : ReadoutPlan P (S.B i * S.c i) (fun _ _ ↦ True)
        (fun x s ↦ ∀ j, row j x s) :=
      ReadoutPlan.all (L := row) (fun j ↦ ih (u j)) (fun _ _ _ _ _ _ ↦ trivial)
        (fun j _ _ _ hrs hs h hgood t ↦ keepEntry hrs hs _ (h hgood t))
    have hcol (t : Fin (S.m i)) : ReadoutPlan P (readoutSearchCost b (S.B i))
        (fun x r ↦ ∀ j, row j x r) (col t) := by
      refine readoutPlan_region hn hp hi (lt_of_lt_of_le (by decide : 0 < 2) (S.B_ge i))
        (fun j ↦ u j t) _ T ?_
      intro x r h hgood j k hj hk
      rw [show T x = CascadeGood S (i+1) (x ∘ e) from rfl, CascadeGood] at hgood
      exact hgood j k (fun hj' ↦ hj (h j hj' t)) (fun hk' ↦ hk (h k hk' t))
    have hc := ReadoutPlan.all (L := col) hcol
      (fun _ _ _ hrs hs h j hg t ↦ keepEntry hrs hs _ (h j hg t))
      (fun _ _ _ _ hrs hs h hg j ↦ keepEntry hrs hs _ (h hg j))
    rw [S.c_succ]
    refine (hrow.thenPlan hc).weaken ?_
    intro x s _ h hg v
    obtain ⟨⟨j,t⟩,rfl⟩ := (cascadeIndex S i).surjective v
    exact h t hg j

/-- Overlaps between tiles are allowed. Already recorded marks remain true. -/
theorem readoutPlan_cover (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (S : RepairCascadeSchedule (readoutSearchCost b) g) (i : ℕ) {t : ℕ}
    (e : Fin t → (Fin (S.m i) ↪ Fin n)) (hc : ∀ u, ∃ j v, e j v = u) :
    ReadoutPlan P (t * S.c i) (fun _ _ ↦ True)
      (fun x s ↦ x ∈ cascadeGoodSet S i e → s = x) := by
  let L (j : Fin t) (x s : Fin n → Fin 2) :=
    CascadeGood S i (x ∘ e j) → ∀ v, s (e j v) = x (e j v)
  have hh := ReadoutPlan.all (L := L) (fun j ↦ readoutPlan_block hn hp hi S i (e j))
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ hrs hs h hg v ↦ keepEntry hrs hs _ (h hg v))
  refine hh.weaken ?_
  intro x s _ h hg
  funext u
  obtain ⟨j,v,rfl⟩ := hc u
  rw [mem_cascadeGoodSet] at hg
  exact h j (hg j) v

end
end Decoupling.LOCC

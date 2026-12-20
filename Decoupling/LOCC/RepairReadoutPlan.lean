import Decoupling.LOCC.RepairReadoutStep
import Decoupling.LOCC.RepairReadoutRun

/-! A readout plan is specified by what has been learned so far and
what will be known at the end. The continuation test retains the action
on coherences when the two underlying words differ. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

variable {c d : ℕ} {A D E : (Fin n → Fin 2) → (Fin n → Fin 2) → Prop}

/-- The continuation has a common action on all records compatible with both
words. For different words we only need the test with common action zero. -/
def ReadoutPlan (P : CMatrix (a × b)) (cost : ℕ)
    (A D : (Fin n → Fin 2) → (Fin n → Fin 2) → Prop) : Prop :=
  ∀ (r : Fin n → Fin 2) (k : ℕ) (F : (Fin n → Fin 2) →
      Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)),
    (∀ s, BellRealizable k (F s)) →
    ∃ G, BellRealizable (cost+k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z W : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ →
        r ≤ x → r ≤ y → A x r → A y r → (x = y ∨ W = 0) →
        (∀ s, r ≤ s → s ≤ x → s ≤ y → D x s → D y s → (F s).map Z = W) → G.map Z = W

theorem ReadoutPlan.trivial (h : ∀ x r, r ≤ x → A x r → D x r) : ReadoutPlan P 0 A D := by
  intro r k F hF
  rw [Nat.zero_add]
  exact ⟨F r,hF _,fun x y _ _ _ _ rx ry hx hy _ hf ↦
    hf r le_rfl rx ry (h x r rx hx) (h y r ry hy)⟩

theorem ReadoutPlan.weaken (h : ReadoutPlan P c A D)
    (he : ∀ x s, s ≤ x → D x s → E x s) : ReadoutPlan P c A E := by
  intro r k F hF
  obtain ⟨G,hG,hg⟩ := h r k F hF
  refine ⟨G,hG,?_⟩
  intro x y Z W hz hw rx ry hx hy hxy hf
  exact hg x y Z W hz hw rx ry hx hy hxy fun s rs sx sy dx dy ↦
    hf s rs sx sy (he _ _ sx dx) (he _ _ sy dy)

/-- Compose adaptive plans. The second plan may use previously discovered
positions and is charged its full cost on every classical branch. -/
theorem ReadoutPlan.bind {A' D' : (Fin n → Fin 2) → (Fin n → Fin 2) → Prop}
    (h : ReadoutPlan P c A D) (j : ReadoutPlan P d A' D')
    (ha : ∀ x r s, r ≤ s → s ≤ x → A x r → D x s → A' x s)
    (he : ∀ x s t, s ≤ t → t ≤ x → D x s → D' x t → E x t) :
    ReadoutPlan P (c+d) A E := by
  intro r k F hF
  choose H hH hh using fun s ↦ j s k F hF
  obtain ⟨G,hG,hg⟩ := h r _ H hH
  rw [Nat.add_assoc]
  refine ⟨G,hG,?_⟩
  intro x y Z W hz hw rx ry hx hy hxy hf
  refine hg x y Z W hz hw rx ry hx hy hxy ?_
  intro s rs sx sy dx dy
  refine hh s x y Z W hz hw sx sy (ha _ _ _ rs sx hx dx) (ha _ _ _ rs sy hy dy) hxy ?_
  intro t st tx ty ex ey
  exact hf t (rs.trans st) tx ty (he _ _ _ st tx dx ex) (he _ _ _ st ty dy ey)

theorem ReadoutPlan.thenPlan (h : ReadoutPlan P c A D) (j : ReadoutPlan P d D E) :
    ReadoutPlan P (c+d) A E :=
  h.bind j (fun _ _ _ _ _ _ dx ↦ dx) (fun _ _ _ _ _ _ ex ↦ ex)

/-- Iterate over a family of regions. Positive information survives
all further truthful extensions of the record, even for overlapping regions. -/
theorem ReadoutPlan.all {m : ℕ} {L : Fin m → (Fin n → Fin 2) → (Fin n → Fin 2) → Prop}
    (h : ∀ j, ReadoutPlan P c A (L j))
    (ha : ∀ x r s, r ≤ s → s ≤ x → A x r → A x s)
    (hl : ∀ j x r s, r ≤ s → s ≤ x → L j x r → L j x s) :
    ReadoutPlan P (m*c) A (fun x s ↦ ∀ j, L j x s) := by
  suffices hh : ∀ u : Finset (Fin m),
      ReadoutPlan P (u.card*c) A (fun x s ↦ ∀ j ∈ u, L j x s) by
    simpa using hh Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.zero_mul]
    exact ReadoutPlan.trivial fun _ _ _ _ j hj ↦ False.elim (Finset.notMem_empty j hj)
  | @insert j u hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
    refine ih.bind (h j) (fun x r s hrs hs hx _ ↦ ha x r s hrs hs hx) ?_
    intro x s t st tx hs ht l hmem
    rcases Finset.mem_insert.mp hmem with rfl | hu
    · exact ht
    · exact hl l x s t st tx (hs l hu)

end
end Decoupling.LOCC

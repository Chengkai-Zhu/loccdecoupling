import Decoupling.LOCC.SectorStates2
import Decoupling.LOCC.IndKraus

import Decoupling.LOCC.SectorStates
import Decoupling.LOCC.FlaggedConverse

/-!
# Routing of the flagged leaves in the function-label model

Alice's register is modelled by `LeafLabel n b = (Fin n → Fin 3) × (Fin b → Fin 2)`:
`n` qutrit slots and `b` resource qubits. For a routing `e : S ≃ Tin ⊕ Tres`, the
leaves of the achievability protocol are the indicator Kraus maps of
`routeFA e y z` (Alice's output levels), `routeFB e y z` (Bob's output levels)
and `routeD Tin Tres` (the discarded register). The module proves that the
routed output and the discarded register determine the input, evaluates the
number of compatible discarded registers and the structure sum that
identify the output on the flagged input, and concludes that the two leaves
send the unnormalised flagged input to `2^(|x|+b)` times the pure output state.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Alice's register in the function-label model: `n` qutrit slots and `b` qubit slots. -/
abbrev LeafLabel (n b : ℕ) : Type := (Fin n → Fin 3) × (Fin b → Fin 2)

/-- Flags of a label string. -/
def labelFlags {n : ℕ} (u : Fin n → Fin 3) : Fin n → Fin 2 := fun i => qutritFlag (u i)

/-- Level of the Bell half that is routed into the output slot `i` (meaningful
for `i ∈ S`): from an input qutrit slot `t` or from the resource qubit `r`. -/
def routeLevel {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (a : LeafLabel n b) (i : Fin n) : Fin 3 :=
  if h : i ∈ S then
    match e ⟨i, h⟩ with
    | Sum.inl t => a.1 t.1
    | Sum.inr r => if a.2 r.1 = 0 then 0 else 1
  else 2

/-- Alice's output levels: routed Bell halves on `S`, the level `z i` on the
other slots with flag `1`, level `2` on slots with flag `0`. -/
def routeFA {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) : Fin n → Fin 3 :=
  fun i => if i ∈ S then routeLevel e a i else if y i = 1 then bitQ (z i) else 2

/-- Bob's output levels: the same levels as Alice (a Bell pair and the state
`|z_i z_i⟩` have equal levels on both sides). -/
def routeFB {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) : Fin n → Fin 3 :=
  fun i => if i ∈ S then routeLevel e a i else if y i = 1 then bitQ (z i) else 2

/-- The discarded register after routing: the emptied slots hold level `0`. -/
def routeD {n b : ℕ} (Tin : Finset (Fin n)) (Tres : Finset (Fin b)) (a : LeafLabel n b) :
    LeafLabel n b :=
  (fun t => if t ∈ Tin then 0 else a.1 t, fun r => if r ∈ Tres then 0 else a.2 r)

/-- The pair of output strings that a valid routed input produces. -/
def sectorOK {n : ℕ} (y z : Fin n → Fin 2) (S : Finset (Fin n)) (s t : Fin n → Fin 3) : Prop :=
  (∀ i ∈ S, s i = t i ∧ (s i = 0 ∨ s i = 1)) ∧
    (∀ i ∉ S, if y i = 1 then s i = bitQ (z i) ∧ t i = bitQ (z i) else s i = 2 ∧ t i = 2)

/-- The discarded registers that are compatible with the input flags `x`. -/
def dumpOK {n b : ℕ} (x : Fin n → Fin 2) (Tin : Finset (Fin n)) (Tres : Finset (Fin b))
    (d : LeafLabel n b) : Prop :=
  (∀ t ∈ Tin, d.1 t = 0) ∧
    (∀ t ∉ Tin, if x t = 1 then d.1 t = 0 ∨ d.1 t = 1 else d.1 t = 2) ∧
    (∀ r ∈ Tres, d.2 r = 0)

variable {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
  (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))

section Private

/-- On a slot routed from an input qutrit, Alice's output level is the input level. -/
private theorem routeFA_of_inl {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) (p : {i // i ∈ S}) (t : {t // t ∈ Tin})
    (he : e p = Sum.inl t) :
    routeFA e y z a p.1 = a.1 t.1 := by
  simp only [routeFA, ite_eq_left p.2, routeLevel, dite_eq_left p.2, he]

/-- On a slot routed from a resource qubit, Alice's output level is the level of the bit. -/
private theorem routeFA_of_inr {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) (p : {i // i ∈ S}) (r : {r // r ∈ Tres})
    (he : e p = Sum.inr r) :
    routeFA e y z a p.1 = bitQ (a.2 r.1) := by
  simp only [routeFA, ite_eq_left p.2, routeLevel, dite_eq_left p.2, he, bitQ]

/-- The level embedding of a bit is injective. -/
private theorem eq_of_bitQ_eq {c c' : Fin 2} (h : bitQ c = bitQ c') : c = c' := by
  rcases (by omega : c = 0 ∨ c = 1) with hc | hc
  · rcases (by omega : c' = 0 ∨ c' = 1) with hc' | hc'
    · exact hc.trans hc'.symm
    · simp [bitQ, hc, hc'] at h
  · rcases (by omega : c' = 0 ∨ c' = 1) with hc' | hc'
    · simp [bitQ, hc, hc'] at h
    · exact hc.trans hc'.symm

/-- Slot-indexed version of `routeFA_of_inl`. -/
private theorem routeFA_inl {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) {i : Fin n} (hi : i ∈ S) (t : {t // t ∈ Tin})
    (he : e ⟨i, hi⟩ = Sum.inl t) :
    routeFA e y z a i = a.1 t.1 :=
  routeFA_of_inl e y z a ⟨i, hi⟩ t he

/-- Slot-indexed version of `routeFA_of_inr`. -/
private theorem routeFA_inr {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) {i : Fin n} (hi : i ∈ S) (r : {r // r ∈ Tres})
    (he : e ⟨i, hi⟩ = Sum.inr r) :
    routeFA e y z a i = bitQ (a.2 r.1) :=
  routeFA_of_inr e y z a ⟨i, hi⟩ r he

end Private

/-- T5i: the routed output and the discarded register together determine the input. -/
theorem injective_routeFA_routeD (y z : Fin n → Fin 2) :
    Function.Injective (fun a : LeafLabel n b => (routeFA e y z a, routeD Tin Tres a)) := by
  intro a a' h
  have hF : routeFA e y z a = routeFA e y z a' := congrArg Prod.fst h
  have hD : routeD Tin Tres a = routeD Tin Tres a' := congrArg Prod.snd h
  have hu : a.1 = a'.1 := by
    funext t
    by_cases ht : t ∈ Tin
    · have hF' := congrFun hF (e.symm (Sum.inl ⟨t, ht⟩) : {i // i ∈ S}).1
      rw [routeFA_of_inl e y z a _ ⟨t, ht⟩ (Equiv.apply_symm_apply e _),
        routeFA_of_inl e y z a' _ ⟨t, ht⟩ (Equiv.apply_symm_apply e _)] at hF'
      exact hF'
    · have h1 : (routeD Tin Tres a).1 t = a.1 t := by simp only [routeD, ite_eq_right ht]
      have h2 : (routeD Tin Tres a').1 t = a'.1 t := by simp only [routeD, ite_eq_right ht]
      rw [← h1, ← h2, hD]
  have hv : a.2 = a'.2 := by
    funext r
    by_cases hr : r ∈ Tres
    · have hF' := congrFun hF (e.symm (Sum.inr ⟨r, hr⟩) : {i // i ∈ S}).1
      rw [routeFA_of_inr e y z a _ ⟨r, hr⟩ (Equiv.apply_symm_apply e _),
        routeFA_of_inr e y z a' _ ⟨r, hr⟩ (Equiv.apply_symm_apply e _)] at hF'
      exact eq_of_bitQ_eq hF'
    · have h1 : (routeD Tin Tres a).2 r = a.2 r := by simp only [routeD, ite_eq_right hr]
      have h2 : (routeD Tin Tres a').2 r = a'.2 r := by simp only [routeD, ite_eq_right hr]
      rw [← h1, ← h2, hD]
  exact Prod.ext hu hv

/-- T5j: the same for Bob's output. -/
theorem injective_routeFB_routeD (y z : Fin n → Fin 2) :
    Function.Injective (fun a : LeafLabel n b => (routeFB e y z a, routeD Tin Tres a)) := by
  rw [show routeFB e y z = routeFA e y z from rfl]
  exact injective_routeFA_routeD e y z

/-- Bob's output levels are Alice's output levels. -/
private theorem routeFB_eq_routeFA {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : LeafLabel n b) : routeFB e y z a = routeFA e y z a := rfl

section Private

/-- The flag of a Bell-support level is `1`. -/
private theorem qutritFlag_eq_one {u : Fin 3} (h : u = 0 ∨ u = 1) : qutritFlag u = 1 := by
  rcases h with h | h <;> simp [qutritFlag, h]

/-- A level with flag `1` lies in the Bell support. -/
private theorem eq_zero_or_one_of_qutritFlag {u : Fin 3} (h : qutritFlag u = 1) :
    u = 0 ∨ u = 1 := by
  by_cases hu : u = 2
  · rw [qutritFlag, ite_eq_left hu] at h
    exact absurd h (by omega)
  · simp only [qutritFlag, ite_eq_right hu] at h
    omega

/-- A level with flag `0` is `2`. -/
private theorem eq_two_of_qutritFlag {u : Fin 3} (h : qutritFlag u = 0) : u = 2 := by
  by_cases hu : u = 2
  · exact hu
  · simp only [qutritFlag, ite_eq_right hu] at h
    exact absurd h (by omega)

/-- The dump of an input is compatible with its flags. -/
private theorem dumpOK_of_routeD {n b : ℕ} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (x : Fin n → Fin 2) (a d : LeafLabel n b) (hl : labelFlags a.1 = x)
    (h : routeD Tin Tres a = d) : dumpOK x Tin Tres d := by
  have hfst : ∀ t, d.1 t = if t ∈ Tin then (0 : Fin 3) else a.1 t := by
    intro t
    have h1 : d.1 t = (routeD Tin Tres a).1 t := (congrFun (congrArg Prod.fst h) t).symm
    simp only [routeD] at h1
    exact h1
  have hsnd : ∀ r, d.2 r = if r ∈ Tres then (0 : Fin 2) else a.2 r := by
    intro r
    have h1 : d.2 r = (routeD Tin Tres a).2 r := (congrFun (congrArg Prod.snd h) r).symm
    simp only [routeD] at h1
    exact h1
  have hlab : ∀ t, qutritFlag (a.1 t) = x t := fun t => congrFun hl t
  refine ⟨fun t ht => (hfst t).trans (ite_eq_left ht), ?_, fun r hr => (hsnd r).trans (ite_eq_left hr)⟩
  intro t ht
  rw [(hfst t).trans (ite_eq_right ht)]
  by_cases hx : x t = 1
  · rw [ite_eq_left hx]
    have h1 : qutritFlag (a.1 t) = 1 := by rw [hlab t]; exact hx
    exact eq_zero_or_one_of_qutritFlag h1
  · rw [ite_eq_right hx]
    have h0 : x t = 0 := by omega
    exact eq_two_of_qutritFlag ((hlab t).trans h0)

/-- The outputs of an input with the right flags are a valid output pair. -/
private theorem sectorOK_of_route {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (x y z : Fin n → Fin 2) (a : LeafLabel n b) (s t : Fin n → Fin 3)
    (hF : routeFA e y z a = s) (hB : routeFB e y z a = t) (hl : labelFlags a.1 = x)
    (hTin : ∀ t ∈ Tin, x t = 1) : sectorOK y z S s t := by
  have hFB : routeFB e y z a = routeFA e y z a := rfl
  have hlab : ∀ t, qutritFlag (a.1 t) = x t := fun t => congrFun hl t
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [← hF, ← hB, hFB]
  · rw [← hF]
    cases hq : e ⟨i, hi⟩ with
    | inl t' =>
      rw [routeFA_inl e y z a hi t' hq]
      have h1 : qutritFlag (a.1 t'.1) = 1 := by rw [hlab t'.1]; exact hTin t'.1 t'.2
      rcases eq_zero_or_one_of_qutritFlag h1 with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl
    | inr r =>
      rw [routeFA_inr e y z a hi r hq]
      rcases (by omega : a.2 r.1 = 0 ∨ a.2 r.1 = 1) with hc | hc
      · rw [hc]; exact Or.inl bitQ_zero
      · rw [hc]; exact Or.inr bitQ_one
  · have hnotS : ¬ i ∈ S := hi
    rw [← hF, ← hB, hFB]
    simp only [routeFA, ite_eq_right hnotS]
    by_cases hy : y i = 1
    · simp only [ite_eq_left hy]
      exact ⟨trivial, trivial⟩
    · simp only [ite_eq_right hy]
      exact ⟨trivial, trivial⟩

/-- A compatible pair of output strings and dump is produced by some input. -/
private theorem exists_label_of_OK {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (x y z : Fin n → Fin 2) (hTin : ∀ t ∈ Tin, x t = 1) (d : LeafLabel n b) (s t : Fin n → Fin 3)
    (hok : sectorOK y z S s t) (hd : dumpOK x Tin Tres d) :
    ∃ a : LeafLabel n b, labelFlags a.1 = x ∧ routeFA e y z a = s ∧ routeFB e y z a = t ∧
      routeD Tin Tres a = d := by
  have hS := hok.1
  have hnotS := hok.2
  have hst : s = t := by
    funext i
    by_cases hi : i ∈ S
    · exact (hS i hi).1
    · by_cases hy : y i = 1
      · have h2 := hnotS i hi
        rw [ite_eq_left hy] at h2
        exact h2.1.trans h2.2.symm
      · have h2 := hnotS i hi
        rw [ite_eq_right hy] at h2
        exact h2.1.trans h2.2.symm
  obtain ⟨u, v, hu, hv⟩ : ∃ u : Fin n → Fin 3, ∃ v : Fin b → Fin 2,
      (∀ t, u t = if ht : t ∈ Tin then s (e.symm (Sum.inl ⟨t, ht⟩)).1 else d.1 t) ∧
      (∀ r, v r = if hr : r ∈ Tres then
        (if s (e.symm (Sum.inr ⟨r, hr⟩)).1 = 0 then 0 else 1) else d.2 r) :=
    ⟨_, _, fun _ => rfl, fun _ => rfl⟩
  have hlabel : labelFlags (u, v).1 = x := by
    funext t
    simp only [labelFlags]
    rw [hu t]
    by_cases ht : t ∈ Tin
    · rw [dite_eq_left ht]
      have hi := (e.symm (Sum.inl ⟨t, ht⟩) : {i // i ∈ S}).property
      rw [qutritFlag_eq_one (hS _ hi).2, hTin t ht]
    · rw [dite_eq_right ht]
      have h2 := hd.2.1 t ht
      by_cases hx : x t = 1
      · rw [ite_eq_left hx] at h2
        rw [qutritFlag_eq_one h2, hx]
      · rw [ite_eq_right hx] at h2
        have h0 : x t = 0 := by omega
        rw [h2, qutritFlag_two, h0]
  have hD : routeD Tin Tres (u, v) = d := by
    refine Prod.ext ?_ ?_
    · funext t
      simp only [routeD]
      by_cases ht : t ∈ Tin
      · rw [ite_eq_left ht, hd.1 t ht]
      · rw [ite_eq_right ht, hu t, dite_eq_right ht]
    · funext r
      simp only [routeD]
      by_cases hr : r ∈ Tres
      · rw [ite_eq_left hr, hd.2.2 r hr]
      · rw [ite_eq_right hr, hv r, dite_eq_right hr]
  have hF : routeFA e y z (u, v) = s := by
    funext i
    by_cases hi : i ∈ S
    · cases hq : e ⟨i, hi⟩ with
      | inl t' =>
        have h1 : (e.symm (Sum.inl ⟨t'.1, t'.2⟩) : {i // i ∈ S}).1 = i :=
          congrArg Subtype.val ((congrArg (fun q => e.symm q) hq.symm).trans
            (Equiv.symm_apply_apply e ⟨i, hi⟩))
        simp only [routeFA_inl e y z (u, v) hi t' hq, hu t'.1, dite_eq_left t'.2, h1]
      | inr r =>
        have h1 : (e.symm (Sum.inr ⟨r.1, r.2⟩) : {i // i ∈ S}).1 = i :=
          congrArg Subtype.val ((congrArg (fun q => e.symm q) hq.symm).trans
            (Equiv.symm_apply_apply e ⟨i, hi⟩))
        simp only [routeFA_inr e y z (u, v) hi r hq, hv r.1, dite_eq_left r.2, h1]
        rcases (hS i hi).2 with h | h
        · rw [h, ite_eq_left rfl, bitQ_zero]
        · rw [h, ite_eq_right (by omega), bitQ_one]
    · simp only [routeFA, ite_eq_right hi]
      have h2 := hnotS i hi
      by_cases hy : y i = 1
      · rw [ite_eq_left hy] at h2
        rw [ite_eq_left hy, h2.1]
      · rw [ite_eq_right hy] at h2
        rw [ite_eq_right hy, h2.1]
  have hB : routeFB e y z (u, v) = t := by
    rw [routeFB_eq_routeFA e y z, hF]
    exact hst
  exact ⟨(u, v), hlabel, hF, hB, hD⟩

end Private

open scoped Classical in
/-- T5s: for fixed output strings and discarded register there is at most one
input, and exactly one when both are compatible. -/
theorem sum_route_structure (x y z : Fin n → Fin 2) (hTin : ∀ t ∈ Tin, x t = 1)
    (d : LeafLabel n b) (s t : Fin n → Fin 3) :
    (∑ a : LeafLabel n b,
      (if labelFlags a.1 = x ∧ routeFA e y z a = s ∧ routeFB e y z a = t ∧ routeD Tin Tres a = d
        then (1 : ℂ) else 0)) =
    if sectorOK y z S s t ∧ dumpOK x Tin Tres d then 1 else 0 := by
  by_cases hOK : sectorOK y z S s t ∧ dumpOK x Tin Tres d
  · obtain ⟨a, hlabel, hF, hB, hD⟩ := exists_label_of_OK e x y z hTin d s t hOK.1 hOK.2
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left ⟨hlabel, hF, hB, hD⟩, ite_eq_left hOK]
    · intro b _ hb
      by_cases hc : labelFlags b.1 = x ∧ routeFA e y z b = s ∧ routeFB e y z b = t ∧
        routeD Tin Tres b = d
      · exfalso
        apply hb
        apply injective_routeFA_routeD e y z
        show (routeFA e y z b, routeD Tin Tres b) = (routeFA e y z a, routeD Tin Tres a)
        rw [hc.2.1, hF, hc.2.2.2, hD]
      · rw [ite_eq_right hc]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [Finset.sum_eq_zero, ite_eq_right hOK]
    intro a _
    rw [ite_eq_right]
    intro hc
    exact hOK ⟨sectorOK_of_route e x y z a s t hc.2.1 hc.2.2.1 hc.1 hTin,
      dumpOK_of_routeD x a d hc.1 hc.2.2.2⟩

section Private

/-- The indicator of a threefold conjunction factors off its last member; the
decidability instances of each indicator are arguments so that they can be matched. -/
private theorem ind_mul_ind {A B C : Prop} (hABC : Decidable (A ∧ B ∧ C)) (hAB : Decidable (A ∧ B))
    (hC : Decidable C) :
    @ite ℂ (A ∧ B ∧ C) hABC 1 0 = @ite ℂ (A ∧ B) hAB 1 0 * @ite ℂ C hC 1 0 := by
  by_cases h1 : A ∧ B <;> by_cases h3 : C <;> simp [h1, h3]

/-- Conditionals of the same proposition with different decidability instances agree. -/
private theorem ite_inst {P : Prop} (h h' : Decidable P) (u v : ℂ) :
    @ite ℂ P h u v = @ite ℂ P h' u v :=
  ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Conditionals of equivalent predicates coincide. -/
private theorem ite_val_eq_of_iff {A B : Prop} [Decidable A] [Decidable B] (w : ℂ) (h : A ↔ B) :
    (if A then w else 0) = (if B then w else 0) :=
  ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- Indicators of equivalent predicates coincide. -/
private theorem ite_one_eq_of_iff {A B : Prop} [Decidable A] [Decidable B] (h : A ↔ B) :
    (if A then (1 : ℂ) else 0) = (if B then (1 : ℂ) else 0) :=
  ite_val_eq_of_iff 1 h

/-- Sum over all functions of an indicator of a pointwise condition; the
decidability instances are arguments so that they can be matched. -/
private theorem sum_fun_indicator {n : ℕ} {α : Type} [Fintype α] (c : Fin n → α → Prop)
    [instA : ∀ u : Fin n → α, Decidable (∀ t, c t (u t))] [instB : ∀ (t : Fin n) (a : α), Decidable (c t a)] :
    (∑ u : Fin n → α, if ∀ t, c t (u t) then (1 : ℂ) else 0) =
      ∏ t : Fin n, ∑ a : α, if c t a then (1 : ℂ) else 0 := by
  have step1 : (∑ u : Fin n → α, if ∀ t, c t (u t) then (1 : ℂ) else 0) =
      ∑ u : Fin n → α, ∏ t : Fin n, @ite ℂ (c t (u t)) (Classical.propDecidable _) 1 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : ∀ t, c t (u t)
    · rw [ite_eq_left h, Finset.prod_eq_one]
      intro t _
      exact ite_eq_left (h t)
    · have hn : ¬ ∀ t, c t (u t) := h
      push Not at h
      obtain ⟨t, ht⟩ := h
      rw [ite_eq_right hn]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm
  rw [step1, Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.prod_congr rfl (fun t _ => ?_))
  exact ite_inst _ _ _ _

end Private

open scoped Classical in
/-- T5c: number of compatible discarded registers. -/
theorem sum_dumpOK (x : Fin n → Fin 2) (Tin : Finset (Fin n)) (Tres : Finset (Fin b))
    (hTin : ∀ t ∈ Tin, x t = 1) :
    (∑ d : LeafLabel n b, if dumpOK x Tin Tres d then (1 : ℂ) else 0) =
      (2 : ℂ) ^ (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) := by
  classical
  -- the resource register
  have hcoord2 : ∀ r : Fin b, (∑ c : Fin 2, if r ∈ Tres → c = 0 then (1 : ℂ) else 0) =
      if r ∈ Tres then 1 else 2 := by
    intro r
    have h10 : ¬ (1 : Fin 2) = 0 := by omega
    by_cases hr : r ∈ Tres
    · simp only [hr, true_implies, Fin.sum_univ_two, ite_eq_right h10, add_zero, ite_true]
    · simp only [hr, false_implies, ite_true, Fin.sum_univ_two, one_add_one_eq_two, ite_false]
  have hf2 : ∀ r : Fin b, (if r ∈ Tres then (1 : ℂ) else 2) = if (¬ r ∈ Tres) then 2 else 1 := by
    intro r
    by_cases hr : r ∈ Tres
    · simp only [hr, ite_true, not_true, ite_false]
    · simp only [hr, ite_false, not_false_eq_true, ite_true]
  have hcard2 : (Finset.univ.filter fun r : Fin b => ¬ r ∈ Tres).card = b - Tres.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin b))) (fun r => r ∈ Tres)
    have heq : (Finset.univ.filter fun r : Fin b => r ∈ Tres) = Tres := by
      ext r
      simp
    rw [Finset.card_univ, Fintype.card_fin, heq] at h
    omega
  have hsum2 : (∑ v : Fin b → Fin 2, if ∀ r ∈ Tres, v r = 0 then (1 : ℂ) else 0) =
      (2 : ℂ) ^ (b - Tres.card) := by
    have hconv : (∑ v : Fin b → Fin 2, if ∀ r ∈ Tres, v r = 0 then (1 : ℂ) else 0) =
        (∑ v : Fin b → Fin 2, if ∀ r : Fin b, r ∈ Tres → v r = 0 then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl (fun v _ => ite_one_eq_of_iff (by
        constructor <;> intro h r hr <;> exact h r hr))
    rw [hconv, sum_fun_indicator (fun r (c : Fin 2) => r ∈ Tres → c = 0)]
    simp_rw [hcoord2, hf2]
    calc (∏ r : Fin b, if (¬ r ∈ Tres) then (2 : ℂ) else 1)
        = ∏ r ∈ Finset.univ.filter (fun r : Fin b => ¬ r ∈ Tres), (2 : ℂ) :=
          (Finset.prod_filter (fun r : Fin b => ¬ r ∈ Tres) (fun _ : Fin b => (2 : ℂ))).symm
      _ = (2 : ℂ) ^ (Finset.univ.filter fun r : Fin b => ¬ r ∈ Tres).card := Finset.prod_const _
      _ = (2 : ℂ) ^ (b - Tres.card) := by rw [hcard2]
  -- the qutrit register
  have hcoord1 : ∀ t : Fin n, (∑ a : Fin 3, if (t ∈ Tin → a = 0) ∧
      (t ∉ Tin → if x t = 1 then a = 0 ∨ a = 1 else a = 2) then (1 : ℂ) else 0) =
      if t ∈ Tin then 1 else if x t = 1 then 2 else 1 := by
    intro t
    have h10 : ¬ (1 : Fin 3) = 0 := by omega
    have h20 : ¬ (2 : Fin 3) = 0 := by omega
    have h21 : ¬ (2 : Fin 3) = 1 := by omega
    have h02 : ¬ (0 : Fin 3) = 2 := by omega
    have h12 : ¬ (1 : Fin 3) = 2 := by omega
    by_cases ht : t ∈ Tin
    · simp only [ht, true_implies, not_true, false_implies, and_true, Fin.sum_univ_three,
        ite_eq_right h10, ite_eq_right h20, add_zero, ite_true]
    · have hn : ¬ t ∈ Tin := ht
      by_cases hx : x t = 1
      · simp only [hn, false_implies, not_false_eq_true, true_implies, hx, ite_true,
          Fin.sum_univ_three, true_or, or_true, h10, h20, h21, true_and, or_self, ite_false,
          add_zero, one_add_one_eq_two]
      · have hx0 : ¬ x t = 1 := hx
        simp only [hn, false_implies, not_false_eq_true, true_implies, hx0, ite_false,
          Fin.sum_univ_three, h02, h12, ite_true, true_and, ite_false, add_zero, zero_add]
  have hf1 : ∀ t : Fin n, (if t ∈ Tin then (1 : ℂ) else if x t = 1 then 2 else 1) =
      if (¬ t ∈ Tin ∧ x t = 1) then 2 else 1 := by
    intro t
    by_cases ht : t ∈ Tin
    · simp only [ht, ite_true, not_true, false_and, ite_false]
    · by_cases hx : x t = 1
      · simp only [hx, ht, not_false_eq_true, ite_true, ite_false, true_and]
      · simp only [hx, ht, not_false_eq_true, ite_false, and_false]
  have hcard1 : (Finset.univ.filter fun t : Fin n => ¬ t ∈ Tin ∧ x t = 1).card =
      bellFlagCount x - Tin.card := by
    have hsub : Tin ⊆ Finset.univ.filter (fun i : Fin n => x i = 1) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTin t ht⟩
    have heq : (Finset.univ.filter fun t : Fin n => ¬ t ∈ Tin ∧ x t = 1) =
        (Finset.univ.filter (fun i : Fin n => x i = 1)) \ Tin := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact and_comm
    rw [heq, Finset.card_sdiff_of_subset hsub]
    rfl
  have hsum1 : (∑ u : Fin n → Fin 3, if (∀ t ∈ Tin, u t = 0) ∧
      (∀ t ∉ Tin, if x t = 1 then u t = 0 ∨ u t = 1 else u t = 2) then (1 : ℂ) else 0) =
      (2 : ℂ) ^ (bellFlagCount x - Tin.card) := by
    have hconv : (∑ u : Fin n → Fin 3, if (∀ t ∈ Tin, u t = 0) ∧
        (∀ t ∉ Tin, if x t = 1 then u t = 0 ∨ u t = 1 else u t = 2) then (1 : ℂ) else 0) =
        (∑ u : Fin n → Fin 3, if ∀ t : Fin n, (t ∈ Tin → u t = 0) ∧
          (t ∉ Tin → if x t = 1 then u t = 0 ∨ u t = 1 else u t = 2) then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl (fun u _ => ite_one_eq_of_iff (by
        constructor
        · intro h t
          exact ⟨fun ht => h.1 t ht, fun ht => h.2 t ht⟩
        · intro h
          exact ⟨fun t ht => (h t).1 ht, fun t ht => (h t).2 ht⟩))
    rw [hconv, sum_fun_indicator (fun t (a : Fin 3) => (t ∈ Tin → a = 0) ∧
      (t ∉ Tin → if x t = 1 then a = 0 ∨ a = 1 else a = 2))]
    simp_rw [hcoord1, hf1]
    calc (∏ t : Fin n, if (¬ t ∈ Tin ∧ x t = 1) then (2 : ℂ) else 1)
        = ∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t ∈ Tin ∧ x t = 1), (2 : ℂ) :=
          (Finset.prod_filter (fun t : Fin n => ¬ t ∈ Tin ∧ x t = 1) (fun _ : Fin n => (2 : ℂ))).symm
      _ = (2 : ℂ) ^ (Finset.univ.filter fun t : Fin n => ¬ t ∈ Tin ∧ x t = 1).card :=
        Finset.prod_const _
      _ = (2 : ℂ) ^ (bellFlagCount x - Tin.card) := by rw [hcard1]
  -- combine
  rw [Fintype.sum_prod_type]
  rw [show (∑ u : Fin n → Fin 3, ∑ v : Fin b → Fin 2, if dumpOK x Tin Tres (u, v) then (1 : ℂ) else 0) =
      (∑ u : Fin n → Fin 3, if (∀ t ∈ Tin, u t = 0) ∧
        (∀ t ∉ Tin, if x t = 1 then u t = 0 ∨ u t = 1 else u t = 2) then (1 : ℂ) else 0) *
      (∑ v : Fin b → Fin 2, if ∀ r ∈ Tres, v r = 0 then (1 : ℂ) else 0) from by
        rw [Fintype.sum_mul_sum]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        exact ind_mul_ind _ _ _]
  rw [hsum1, hsum2, Nat.cast_add, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [zpow_natCast]


section Private

/-- Two indicators multiply to the indicator of the conjunction (instances as arguments). -/
private theorem ind_mul_ind2 {A B : Prop} (hAB : Decidable (A ∧ B)) (hA : Decidable A)
    (hB : Decidable B) :
    @ite ℂ (A ∧ B) hAB 1 0 = @ite ℂ A hA 1 0 * @ite ℂ B hB 1 0 := by
  by_cases h1 : A <;> by_cases h2 : B <;> simp [h1, h2]

/-- A conditional with value `w` is the indicator times `w`. -/
private theorem ite_mul {P : Prop} [Decidable P] (w : ℂ) :
    (if P then w else 0) = (if P then (1 : ℂ) else 0) * w := by
  by_cases h : P <;> simp only [h, ite_true, ite_false, zero_mul, one_mul]

/-- A conditional with value an indicator times the conjugate of another indicator,
under a side condition, is an indicator. -/
private theorem ite_ind_mul_star {C A B : Prop} (hC : Decidable C) (hA : Decidable A)
    (hB : Decidable B) (hCAB : Decidable (C ∧ A ∧ B)) :
    @ite ℂ C hC (@ite ℂ A hA 1 0 * star (@ite ℂ B hB 1 0)) 0 =
      @ite ℂ (C ∧ A ∧ B) hCAB 1 0 := by
  by_cases h1 : C <;> by_cases h2 : A <;> by_cases h3 : B <;> simp [h1, h2, h3]

/-- Double sums of indicators coupled by equal values of `D` factor through the fibres of
`D`; the decidability instances are arguments so that they can be matched. -/
private theorem sum_sum_indicator_fiber {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → κ)
    (f g : ι → Prop) [instC : ∀ ia ia' : ι, Decidable (f ia ∧ g ia' ∧ D ia = D ia')]
    [instF : ∀ (d : κ) (ia : ι), Decidable (f ia ∧ d = D ia)]
    [instG : ∀ (d : κ) (ia' : ι), Decidable (g ia' ∧ d = D ia')] :
    (∑ ia : ι, ∑ ia' : ι, if f ia ∧ g ia' ∧ D ia = D ia' then (1 : ℂ) else 0) =
      ∑ d : κ, (∑ ia : ι, if f ia ∧ d = D ia then (1 : ℂ) else 0) *
        (∑ ia' : ι, if g ia' ∧ d = D ia' then (1 : ℂ) else 0) := by
  classical
  have step1 : (∑ ia : ι, ∑ ia' : ι, if f ia ∧ g ia' ∧ D ia = D ia' then (1 : ℂ) else 0) =
      ∑ ia : ι, ∑ ia' : ι, ∑ d : κ,
        if (f ia ∧ d = D ia) ∧ (g ia' ∧ d = D ia') then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
    rw [Finset.sum_eq_single (D ia)]
    · by_cases hf : f ia <;> by_cases hg : g ia' <;> by_cases hd : D ia = D ia' <;>
        simp only [hf, hg, hd, and_true, and_false, ite_true, ite_false]
    · intro d _ hd
      exact ite_eq_right (fun h => hd h.1.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [step1]
  refine Eq.trans (Finset.sum_congr rfl (fun ia _ => Finset.sum_comm)) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
  exact ind_mul_ind2 _ _ _

end Private

open scoped Classical in
/-- T5a: the amplitude of a valid output pair. -/
theorem sectorPureAmp_eq (y z : Fin n → Fin 2) (S : Finset (Fin n)) (hS : ∀ i ∈ S, y i = 1)
    (p : (Fin n → Fin 3) × (Fin n → Fin 3)) :
    sectorPureAmp y z S p =
      if sectorOK y z S p.1 p.2 then
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ S.card else 0 := by
  classical
  have hslot : ∀ (r : (Fin n → Fin 3) × (Fin n → Fin 3)) (i : Fin n),
      (if y i = 0 then flagAmp 0 (r.1 i) (r.2 i)
        else if i ∈ S then flagAmp 1 (r.1 i) (r.2 i)
        else (if r.1 i = bitQ (z i) then 1 else 0) * (if r.2 i = bitQ (z i) then 1 else 0)) =
        (if (if i ∈ S then r.1 i = r.2 i ∧ (r.1 i = 0 ∨ r.1 i = 1)
          else if y i = 1 then r.1 i = bitQ (z i) ∧ r.2 i = bitQ (z i)
          else r.1 i = 2 ∧ r.2 i = 2)
          then (if i ∈ S then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) else 0) := by
    intro r i
    have h01 : ¬ (0 : Fin 2) = 1 := by omega
    by_cases hi : i ∈ S
    · have hy : y i = 1 := hS i hi
      have hy0 : ¬ y i = 0 := by omega
      simp only [ite_eq_right hy0, ite_eq_left hi, flagAmp, ite_true]
      exact ite_val_eq_of_iff (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        ⟨fun h => ⟨h.1, eq_zero_or_one_of_qutritFlag h.2⟩,
          fun h => ⟨h.1, qutritFlag_eq_one h.2⟩⟩
    · by_cases hy : y i = 0
      · have hy1 : ¬ y i = 1 := by omega
        simp only [ite_eq_right hi, ite_eq_left hy, flagAmp, h01, ite_false, ite_eq_right hy1]
        refine ite_one_eq_of_iff ⟨fun h => ⟨eq_two_of_qutritFlag h.2,
            h.1.symm.trans (eq_two_of_qutritFlag h.2)⟩, fun h => ⟨h.1.trans h.2.symm, ?_⟩⟩
        rw [h.1]
        exact qutritFlag_two
      · have hy1 : y i = 1 := by omega
        simp only [ite_eq_right hi, ite_eq_right hy, ite_eq_left hy1]
        exact (ind_mul_ind2 _ _ _).symm
  have hiff : sectorOK y z S p.1 p.2 ↔ ∀ i : Fin n,
      (if i ∈ S then p.1 i = p.2 i ∧ (p.1 i = 0 ∨ p.1 i = 1)
        else if y i = 1 then p.1 i = bitQ (z i) ∧ p.2 i = bitQ (z i)
        else p.1 i = 2 ∧ p.2 i = 2) := by
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]; exact h.1 i hi
      · rw [ite_eq_right hi]; exact h.2 i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' := h i
        rw [ite_eq_left hi] at hi'
        exact hi'
      · have hi' := h i
        rw [ite_eq_right hi] at hi'
        exact hi'
  rw [sectorPureAmp]
  simp_rw [hslot p]
  by_cases h : sectorOK y z S p.1 p.2
  · have h' := hiff.mp h
    rw [ite_eq_left h, Finset.prod_congr rfl (fun i _ => ite_eq_left (h' i))]
    calc (∏ i : Fin n, (if i ∈ S then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
          have h₂ := (Finset.prod_filter (s := (Finset.univ : Finset (Fin n)))
            (fun i : Fin n => i ∈ S) (fun _ : Fin n => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)).symm
          exact (Finset.prod_congr rfl (fun i _ => ite_inst _ _ _ _)).trans h₂
      _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ S.card := by
          have hf : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by
            ext i
            simp
          rw [Finset.prod_const, hf]
  · have hn : ¬ ∀ i : Fin n, (if i ∈ S then p.1 i = p.2 i ∧ (p.1 i = 0 ∨ p.1 i = 1)
        else if y i = 1 then p.1 i = bitQ (z i) ∧ p.2 i = bitQ (z i)
        else p.1 i = 2 ∧ p.2 i = 2) := fun hc => h (hiff.mpr hc)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), ite_eq_right h]

/-- T5m: the two leaves map the flagged input `|φ_x⟩ ⊗ Φ_b` (without its
normalisation) to `2^(|x|+b)` times the pure output state of the outcome `(y, z)`.
The Kronecker formula `hK` is supplied by T1d at integration.
(The hypothesis `hS` is needed: without it the statement is false, e.g. `n = 1`, `b = 0`,
`x = 1`, `y = 0`, `S = Tin = {0}`, `Tres = ∅`.) -/
theorem kron_route_flagged_of_hK (x y z : Fin n → Fin 2) (hTin : ∀ t ∈ Tin, x t = 1)
    (hcard : Tin.card + Tres.card = S.card) (hS : ∀ i ∈ S, y i = 1)
    (hK : ∀ (ψ χ : LeafLabel n b × LeafLabel n b → ℂ) (p p' : (Fin n → Fin 3) × (Fin n → Fin 3)),
      MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
        (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
        (Matrix.of fun a a' => ψ a * star (χ a')) p p' =
      ∑ ia : LeafLabel n b, ∑ ia' : LeafLabel n b, ∑ ib : LeafLabel n b, ∑ ib' : LeafLabel n b,
        (if routeFA e y z ia = p.1 ∧ routeFB e y z ib = p.2 ∧ routeFA e y z ia' = p'.1 ∧
          routeFB e y z ib' = p'.2 ∧ routeD Tin Tres ia = routeD Tin Tres ia' ∧
          routeD Tin Tres ib = routeD Tin Tres ib' then ψ (ia, ib) * star (χ (ia', ib')) else 0)) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
      (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
      (rankOneMatrix fun a : LeafLabel n b × LeafLabel n b =>
        if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0) =
      (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) •
        Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p') := by
  classical
  -- the entry of the channel output
  have hentry : ∀ p p' : (Fin n → Fin 3) × (Fin n → Fin 3),
      MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
        (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
        (Matrix.of fun (a : LeafLabel n b × LeafLabel n b) (a' : LeafLabel n b × LeafLabel n b) =>
          (if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0) *
            star (if labelFlags a'.1.1 = x ∧ a'.1 = a'.2 then (1 : ℂ) else 0)) p p' =
        (if sectorOK y z S p.1 p.2 ∧ sectorOK y z S p'.1 p'.2 then (1 : ℂ) else 0) *
          (2 : ℂ) ^ (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) := by
    intro p p'
    -- the amplitude of a dump `d` and an output pair `q` (T5s)
    have hAmp : ∀ (d : LeafLabel n b) (q : (Fin n → Fin 3) × (Fin n → Fin 3)),
        (∑ a : LeafLabel n b, if labelFlags a.1 = x ∧ routeFA e y z a = q.1 ∧
          routeFB e y z a = q.2 ∧ routeD Tin Tres a = d then (1 : ℂ) else 0) =
          (if sectorOK y z S q.1 q.2 ∧ dumpOK x Tin Tres d then 1 else 0) := fun d q =>
      (Finset.sum_congr rfl (fun a _ => ite_inst _ _ _ _)).trans
        ((sum_route_structure e x y z hTin d q.1 q.2).trans (ite_inst _ _ _ _))
    -- the entry as a sum over the dumps, evaluated with T5s and T5c
    have hF : (∑ d : LeafLabel n b,
        (∑ a : LeafLabel n b, if labelFlags a.1 = x ∧ routeFA e y z a = p.1 ∧
          routeFB e y z a = p.2 ∧ routeD Tin Tres a = d then (1 : ℂ) else 0) *
        (∑ a : LeafLabel n b, if labelFlags a.1 = x ∧ routeFA e y z a = p'.1 ∧
          routeFB e y z a = p'.2 ∧ routeD Tin Tres a = d then (1 : ℂ) else 0)) =
        (if sectorOK y z S p.1 p.2 ∧ sectorOK y z S p'.1 p'.2 then (1 : ℂ) else 0) *
          (2 : ℂ) ^ (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) := by
      have hterm : ∀ d : LeafLabel n b,
          (if sectorOK y z S p.1 p.2 ∧ dumpOK x Tin Tres d then (1 : ℂ) else 0) *
            (if sectorOK y z S p'.1 p'.2 ∧ dumpOK x Tin Tres d then (1 : ℂ) else 0) =
          (if sectorOK y z S p.1 p.2 ∧ sectorOK y z S p'.1 p'.2 then (1 : ℂ) else 0) *
            (if dumpOK x Tin Tres d then (1 : ℂ) else 0) := by
        intro d
        by_cases h1 : sectorOK y z S p.1 p.2 <;> by_cases h2 : sectorOK y z S p'.1 p'.2 <;>
          by_cases hd : dumpOK x Tin Tres d <;>
          simp only [h1, h2, hd, true_and, false_and, ite_true, ite_false, mul_one, mul_zero]
      refine Eq.trans (Finset.sum_congr rfl (fun d _ => congrArg₂ (· * ·) (hAmp d p) (hAmp d p'))) ?_
      refine Eq.trans (Finset.sum_congr rfl (fun d _ => hterm d)) ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_congr rfl (fun d _ => ite_inst _ _ _ _)).trans (sum_dumpOK x Tin Tres hTin)
    -- the quadruple sum of `hK`
    rw [hK _ _ p p']
    simp only [ite_ind_mul_star]
    -- only `ib = ia` and `ib' = ia'` contribute
    refine Eq.trans (Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ =>
      (Finset.sum_eq_single ia
        (fun c _ hc => Finset.sum_eq_zero (fun ib' _ => ite_eq_right (fun h => hc h.2.1.2.symm)))
        (fun h => absurd (Finset.mem_univ ia) h)).trans
      (Finset.sum_eq_single ia'
        (fun c _ hc => ite_eq_right (fun h => hc h.2.2.2.symm))
        (fun h => absurd (Finset.mem_univ ia') h))))) ?_
    -- tidy the surviving indicator
    refine Eq.trans (Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ =>
      ite_one_eq_of_iff (B := (labelFlags ia.1 = x ∧ routeFA e y z ia = p.1 ∧
          routeFB e y z ia = p.2) ∧
        (labelFlags ia'.1 = x ∧ routeFA e y z ia' = p'.1 ∧ routeFB e y z ia' = p'.2) ∧
        routeD Tin Tres ia = routeD Tin Tres ia') ?_))) ?_
    · simp only [and_comm, and_left_comm, and_assoc, and_self, true_and]
    -- factor through the fibres of the dump
    · refine Eq.trans ?_ (Eq.trans (sum_sum_indicator_fiber (routeD Tin Tres)
        (fun ia => labelFlags ia.1 = x ∧ routeFA e y z ia = p.1 ∧ routeFB e y z ia = p.2)
        (fun ia' => labelFlags ia'.1 = x ∧ routeFA e y z ia' = p'.1 ∧ routeFB e y z ia' = p'.2)) ?_)
      · exact Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ =>
          ite_inst _ _ _ _))
      -- identify the fibre sums
      · refine Eq.trans ?_ hF
        exact Finset.sum_congr rfl (fun d _ => congrArg₂ (· * ·)
          (Finset.sum_congr rfl (fun a _ =>
            (ite_one_eq_of_iff (B := labelFlags a.1 = x ∧ routeFA e y z a = p.1 ∧
              routeFB e y z a = p.2 ∧ routeD Tin Tres a = d)
              ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.symm⟩,
                fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.symm⟩⟩).trans (ite_inst _ _ _ _)))
          (Finset.sum_congr rfl (fun a _ =>
            (ite_one_eq_of_iff (B := labelFlags a.1 = x ∧ routeFA e y z a = p'.1 ∧
              routeFB e y z a = p'.2 ∧ routeD Tin Tres a = d)
              ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.symm⟩,
                fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.symm⟩⟩).trans (ite_inst _ _ _ _))))
  -- the pure amplitude
  have hamp : ∀ q q' : (Fin n → Fin 3) × (Fin n → Fin 3),
      sectorPureAmp y z S q * star (sectorPureAmp y z S q') =
        (if sectorOK y z S q.1 q.2 ∧ sectorOK y z S q'.1 q'.2 then (1 : ℂ) else 0) *
          ((1 : ℂ) / 2) ^ (S.card : ℕ) := by
    intro q q'
    have hstar : ∀ r : (Fin n → Fin 3) × (Fin n → Fin 3),
        star (if sectorOK y z S r.1 r.2 then (1 : ℂ) else 0) =
          (if sectorOK y z S r.1 r.2 then (1 : ℂ) else 0) := by
      intro r
      by_cases h : sectorOK y z S r.1 r.2 <;>
        simp only [h, ite_true, ite_false, star_one, star_zero]
    have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (S.card : ℕ) *
        (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) ^ (S.card : ℕ) = ((1 : ℂ) / 2) ^ (S.card : ℕ) := by
      rw [← mul_pow, sqrt_two_inv_mul_star]
    rw [sectorPureAmp_eq y z S hS q, sectorPureAmp_eq y z S hS q',
      ite_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (S.card : ℕ)),
      ite_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (S.card : ℕ)),
      star_mul, star_pow, hstar q']
    have hstep2 : ((if sectorOK y z S q.1 q.2 then (1 : ℂ) else 0) *
          (if sectorOK y z S q'.1 q'.2 then (1 : ℂ) else 0)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (S.card : ℕ) *
          (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) ^ (S.card : ℕ)) =
        (if sectorOK y z S q.1 q.2 ∧ sectorOK y z S q'.1 q'.2 then (1 : ℂ) else 0) *
          ((1 : ℂ) / 2) ^ (S.card : ℕ) :=
      (congrArg₂ (· * ·) (ind_mul_ind2 _ _ _).symm rfl).trans (congrArg₂ (· * ·) rfl hc)
    refine Eq.trans ?_ hstep2
    simp only [mul_comm, mul_left_comm, mul_assoc]
  -- the exponents
  have hsub : Tin ⊆ Finset.univ.filter (fun i : Fin n => x i = 1) := fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTin t ht⟩
  have hTinle : Tin.card ≤ bellFlagCount x :=
    le_trans (Finset.card_le_card hsub) (le_of_eq (by rfl))
  have hresle : Tres.card ≤ b := by
    simpa using (Finset.card_le_univ Tres : Tres.card ≤ Fintype.card (Fin b))
  have hexp : (2 : ℂ) ^ (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) =
      (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) * ((1 : ℂ) / 2) ^ (S.card : ℕ) := by
    have hEq : (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) =
        ((bellFlagCount x + b : ℕ) : ℤ) + (-((S.card : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_sub hTinle, Nat.cast_sub hresle, Nat.cast_add]
      omega
    rw [hEq, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_neg, one_div, inv_pow]
    simp only [zpow_natCast]
  ext p p'
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine Eq.trans (hentry p p') ?_
  rw [hamp p p', hexp]
  ring

end

end Decoupling.LOCC

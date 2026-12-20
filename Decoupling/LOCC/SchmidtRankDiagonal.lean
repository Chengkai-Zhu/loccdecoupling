import Decoupling.LOCC.SchmidtClass

/-!
# Schmidt rank of a diagonal indicator

The amplitude `(x, y) ↦ if P x ∧ x = y then 1 else 0` is the "identity" on a
subset of a system paired with itself.  Its coefficient matrix is the diagonal
projector onto the subset, and its Schmidt rank is the number of elements of
the subset.  The proof exhibits the range of the coefficient matrix as the
image of the injective linear map that extends a vector on the subset by zero.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT
open Matrix

namespace Decoupling.LOCC

noncomputable section

/-- Restriction of a vector to a subset, as a linear map. -/
def restrictLinear {T : Type} (P : T → Prop) [DecidablePred P] :
    (T → ℂ) →ₗ[ℂ] ({z : T // P z} → ℂ) :=
  LinearMap.funLeft ℂ ℂ (Subtype.val : {z : T // P z} → T)

/-- Extension by zero, as a linear map. -/
def extendLinear {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P] :
    ({z : T // P z} → ℂ) →ₗ[ℂ] (T → ℂ) :=
  LinearMap.pi fun i => ∑ s : {z : T // P z},
    (LinearMap.proj s).smulRight (if i = (s : T) then (1 : ℂ) else 0)

theorem extendLinear_apply {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P]
    (y : {z : T // P z} → ℂ) (i : T) :
    extendLinear P y i = ∑ s : {z : T // P z}, if i = (s : T) then y s else 0 := by
  simp [extendLinear]

theorem extendLinear_injective {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P] :
    Function.Injective (extendLinear P) := by
  intro y y' h
  ext s
  have hfun := congrFun h (s : T)
  simp only [extendLinear_apply] at hfun
  rw [Finset.sum_eq_single s, Finset.sum_eq_single s] at hfun
  · simpa using hfun
  · intro t _ ht
    have hne : (s : T) ≠ (t : T) := fun heq => ht (Subtype.ext heq.symm)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ s) hnot
  · intro t _ ht
    have hne : (s : T) ≠ (t : T) := fun heq => ht (Subtype.ext heq.symm)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ s) hnot

theorem restrictLinear_surjective {T : Type} (P : T → Prop) [DecidablePred P] :
    Function.Surjective (restrictLinear P) :=
  LinearMap.funLeft_surjective_of_injective ℂ ℂ _ Subtype.val_injective

theorem restrictExtend {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P]
    (x : T → ℂ) (i : T) : extendLinear P (restrictLinear P x) i = if P i then x i else 0 := by
  rw [extendLinear_apply]
  by_cases h : P i
  · rw [ite_eq_left (t := x i) h, Finset.sum_eq_single ⟨i, h⟩]
    · simp [restrictLinear]
    · intro t _ ht
      have hne : i ≠ (t : T) := fun heq => ht (Subtype.ext heq.symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right (t := x i) h]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : i ≠ (t : T) := fun heq => h (heq ▸ t.2)
    simp [hne]

/-- The diagonal indicator of a subset acts on a vector by keeping the entries
inside the subset. -/
theorem indicator_mulVec {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P]
    (x : T → ℂ) (r : T) :
    (schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0) *ᵥ x) r =
      if P r then x r else 0 := by
  show (∑ j : T, (if P j ∧ j = r then (1 : ℂ) else 0) * x j) = _
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    have hne : j ≠ r := fun heq => hj (heq ▸ rfl)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- The Schmidt rank of the diagonal indicator of a subset is the size of the
subset. -/
theorem schmidtRank_indicator {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P] :
    schmidtRank (fun x : T × T => if P x.1 ∧ x.1 = x.2 then (1 : ℂ) else 0) =
      Fintype.card {z : T // P z} := by
  classical
  set eT := WithLp.linearEquiv 2 ℂ (T → ℂ) with heT
  set eS := WithLp.linearEquiv 2 ℂ ({z : T // P z} → ℂ) with heS
  set L : EuclideanSpace ℂ {z : T // P z} →ₗ[ℂ] EuclideanSpace ℂ T :=
    eT.symm.toLinearMap ∘ₗ extendLinear P ∘ₗ eS.toLinearMap with hL
  have hcomp : ∀ x : EuclideanSpace ℂ T,
      (schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)).toEuclideanLin x =
        L (eS.symm (restrictLinear P (eT x))) := by
    intro x
    rw [WithLp.ext_iff]
    have h1 : ((schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)).toEuclideanLin
        x).ofLp = (schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)) *ᵥ
        x.ofLp := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    have h2 : (L (eS.symm (restrictLinear P (eT x)))).ofLp =
        extendLinear P (restrictLinear P (eT x)) := by
      show ((eT.symm.toLinearMap ∘ₗ extendLinear P ∘ₗ eS.toLinearMap)
        (eS.symm (restrictLinear P (eT x)))).ofLp = _
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      show (eT.symm (extendLinear P (eS (eS.symm (restrictLinear P (eT x)))))).ofLp = _
      rw [eS.apply_symm_apply]
      show (WithLp.toLp 2 (extendLinear P (restrictLinear P (eT x)))).ofLp = _
      exact WithLp.ofLp_toLp 2 _
    rw [h1, h2]
    funext r
    show ((schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)) *ᵥ x.ofLp) r =
      extendLinear P (restrictLinear P (eT x)) r
    rw [indicator_mulVec, restrictExtend]
    rfl
  have hinj : Function.Injective L := by
    intro a b hab
    have h1 : (extendLinear P ∘ₗ eS.toLinearMap) a = (extendLinear P ∘ₗ eS.toLinearMap) b := by
      apply eT.symm.injective
      exact hab
    have h2 : eS a = eS b := extendLinear_injective _ h1
    exact eS.injective h2
  have hr : LinearMap.range
      (schmidtCoeff (fun z : T × T => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)).toEuclideanLin =
      LinearMap.range L := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨eS.symm (restrictLinear P (eT x)), (hcomp x).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := restrictLinear_surjective P (eS a)
      refine ⟨eT.symm v, ?_⟩
      have hxs : eS.symm (restrictLinear P (eT (eT.symm v))) = a := by
        rw [eT.apply_symm_apply, hv, eS.symm_apply_apply]
      rw [hcomp (eT.symm v), hxs]
  unfold schmidtRank
  rw [hr, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]

end

end Decoupling.LOCC

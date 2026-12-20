import Decoupling.LOCC.SectorStates
import Decoupling.LOCC.FlaggedConverse

/-!
# Indicator Kraus maps

For maps `F : ι → α` (the output) and `D : ι → κ` (the discarded register), the
indicator Kraus operators `K_d s i = [F i = s ∧ D i = d]` describe the channel
that reads the output `F i` and discards `D i`. When `(F, D)` is injective the
channel is trace preserving. The module proves the entrywise action of one such
map and of the Kronecker product of two.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## T1: indicator Kraus maps (generic) -/

section Generic

variable {α ι κ αB ιB κB : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype αB] [DecidableEq αB] [Fintype ιB] [DecidableEq ιB]
  [Fintype κB] [DecidableEq κB]

/-- Indicator Kraus operators: `K_d s i = 1` exactly when `F i = s` and `D i = d`. -/
def indKraus (F : ι → α) (D : ι → κ) : κ → Matrix α ι ℂ :=
  fun d => Matrix.of fun s i => if F i = s ∧ D i = d then 1 else 0

omit [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Entry of an indicator Kraus operator. -/
private theorem indKraus_apply (F : ι → α) (D : ι → κ) (d : κ) (s : α) (i : ι) :
    indKraus F D d s i = if F i = s ∧ D i = d then (1 : ℂ) else 0 := rfl

omit [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Entry of the adjoint of an indicator Kraus operator (the entries are real). -/
private theorem indKraus_conjTranspose_apply (F : ι → α) (D : ι → κ) (d : κ) (s : α) (i : ι) :
    (indKraus F D d).conjTranspose i s = if F i = s ∧ D i = d then (1 : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, indKraus_apply]
  by_cases hc : F i = s ∧ D i = d
  · rw [ite_eq_left hc, star_one]
  · rw [ite_eq_right hc, star_zero]

omit [Fintype ι] in
/-- T1a -/
theorem krausAdjoint_indKraus (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) :
    MatrixMap.krausAdjoint (indKraus F D) 1 = 1 := by
  ext i i'
  simp only [MatrixMap.krausAdjoint, Matrix.sum_apply, Matrix.mul_one, Matrix.mul_apply,
    indKraus_conjTranspose_apply, indKraus_apply, Matrix.one_apply]
  have hinner (d : κ) : ∑ t : α, (if F i = t ∧ D i = d then (1 : ℂ) else 0) *
      (if F i' = t ∧ D i' = d then (1 : ℂ) else 0) =
      (if D i = d then (1 : ℂ) else 0) * (if F i' = F i ∧ D i' = d then (1 : ℂ) else 0) := by
    refine Eq.trans (Finset.sum_eq_single (F i) ?_ ?_) ?_
    · intro b _ hb
      have hnb : ¬ (F i = b ∧ D i = d) := fun hb' => hb hb'.1.symm
      simp only [hnb, ite_false, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
    · congr 1
      by_cases hd : D i = d
      · simp only [true_and, ite_eq_left hd]
      · simp only [true_and, ite_eq_right hd]
  simp only [hinner]
  refine Eq.trans (Finset.sum_eq_single (D i) ?_ ?_) ?_
  · intro b _ hb
    have hnb : ¬ (D i = b) := fun hb' => hb hb'.symm
    simp only [hnb, ite_false, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn
  · simp only [ite_true, one_mul]
    by_cases hii : i = i'
    · subst hii
      simp only [true_and, ite_true]
    · have hne : ¬ (F i' = F i ∧ D i' = D i) := fun hc => hii (h (Prod.ext hc.1 hc.2)).symm
      simp only [ite_eq_right hne, ite_eq_right hii]

/-- The channel with the indicator Kraus operators. -/
def indKrausChannel (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) : Channel ι α where
  map := MatrixMap.ofKraus (indKraus F D)
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  tracePreserving := MatrixMap.ofKraus_tracePreserving_of_krausAdjoint_one _
    (krausAdjoint_indKraus F D h)
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_isCompletelyPositive _)

theorem indKrausChannel_map (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) :
    (indKrausChannel F D h).map = MatrixMap.ofKraus (indKraus F D) := rfl

/-- Move the outermost of three sums to the innermost position. -/
private theorem sum_sum_sum_comm {γ : Type} [AddCommMonoid γ] {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] (g : A → B → C → γ) :
    (∑ a : A, ∑ b : B, ∑ c : C, g a b c) = ∑ c : C, ∑ b : B, ∑ a : A, g a b c := by
  calc (∑ a : A, ∑ b : B, ∑ c : C, g a b c)
      = ∑ b : B, ∑ a : A, ∑ c : C, g a b c := Finset.sum_comm
    _ = ∑ b : B, ∑ c : C, ∑ a : A, g a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c : C, ∑ b : B, ∑ a : A, g a b c := Finset.sum_comm

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
/-- The Kraus-index sum of a pair of indicator columns, weighted by a matrix entry. -/
private theorem sum_indKraus_mul (F : ι → α) (D : ι → κ) (X : CMatrix ι) (s s' : α) (i i' : ι) :
    (∑ d : κ, (if F i = s ∧ D i = d then (1 : ℂ) else 0) * X i i' *
      (if F i' = s' ∧ D i' = d then (1 : ℂ) else 0)) =
      if F i = s ∧ F i' = s' ∧ D i = D i' then X i i' else 0 := by
  by_cases h1 : F i = s
  · by_cases h2 : F i' = s'
    · rw [Finset.sum_eq_single_of_mem (D i) (Finset.mem_univ _)
        (fun b _ hb => by
          have hnb : ¬ (D i = b) := fun hb' => hb hb'.symm
          simp only [h1, h2, hnb, true_and, ite_false, zero_mul])]
      by_cases h3 : D i' = D i
      · simp only [h1, h2, h3, true_and, ite_true, one_mul, mul_one]
      · simp only [h1, h2, true_and, ite_true, ite_eq_right h3, one_mul, mul_zero,
          ite_eq_right (Ne.symm h3)]
    · simp only [h2, false_and, ite_false, mul_zero, Finset.sum_const_zero, and_false]
  · simp only [h1, false_and, ite_false, zero_mul, Finset.sum_const_zero]

/-- T1b: entrywise action of one indicator Kraus map (no injectivity needed). -/
theorem ofKraus_indKraus_apply (F : ι → α) (D : ι → κ) (X : CMatrix ι) (s s' : α) :
    MatrixMap.ofKraus (indKraus F D) X s s' =
      ∑ i : ι, ∑ i' : ι,
        (if F i = s ∧ F i' = s' ∧ D i = D i' then X i i' else 0) := by
  change (∑ d : κ, indKraus F D d * X * (indKraus F D d).conjTranspose) s s' = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, indKraus_apply, indKraus_conjTranspose_apply,
    Finset.sum_mul]
  rw [sum_sum_sum_comm]
  exact Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun i' _ => sum_indKraus_mul F D X s s' i i'))

/-- Swap the two pairs of a quadruple sum over two finite types. -/
private theorem sum_four_comm {γ : Type} [AddCommMonoid γ] {A B : Type} [Fintype A] [Fintype B]
    (g : B → B → A → A → γ) :
    (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A, g j j' i i') =
      ∑ i : A, ∑ i' : A, ∑ j : B, ∑ j' : B, g j j' i i' := by
  calc (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A, g j j' i i')
      = (∑ p : B × B, ∑ i : A, ∑ i' : A, g p.1 p.2 i i') :=
        (Fintype.sum_prod_type (fun p : B × B => ∑ i : A, ∑ i' : A, g p.1 p.2 i i')).symm
    _ = (∑ p : B × B, ∑ q : A × A, g p.1 p.2 q.1 q.2) :=
        Finset.sum_congr rfl (fun p _ =>
          (Fintype.sum_prod_type (fun q : A × A => g p.1 p.2 q.1 q.2)).symm)
    _ = (∑ q : A × A, ∑ p : B × B, g p.1 p.2 q.1 q.2) :=
        Finset.sum_comm
    _ = (∑ q : A × A, ∑ j : B, ∑ j' : B, g j j' q.1 q.2) :=
        Finset.sum_congr rfl (fun q _ =>
          Fintype.sum_prod_type (fun p : B × B => g p.1 p.2 q.1 q.2))
    _ = (∑ i : A, ∑ i' : A, ∑ j : B, ∑ j' : B, g j j' i i') :=
        Fintype.sum_prod_type (fun q : A × A => ∑ j : B, ∑ j' : B, g j j' q.1 q.2)

/-- The indicator Kraus map on a matrix unit. -/
private theorem ofKraus_indKraus_single (F : ι → α) (D : ι → κ) (s s' : α) (i i' : ι) :
    MatrixMap.ofKraus (indKraus F D) (Matrix.single i i' (1 : ℂ)) s s' =
      if F i = s ∧ F i' = s' ∧ D i = D i' then (1 : ℂ) else 0 := by
  rw [ofKraus_indKraus_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun p _ hp => by
        have hp' : ¬ (i = p) := fun h => hp h.symm
        simp only [Matrix.single_apply, hp', false_and, ite_false, ite_self,
          Finset.sum_const_zero])]
  rw [Finset.sum_eq_single_of_mem i' (Finset.mem_univ _)
      (fun p _ hp => by
        have hp' : ¬ (i' = p) := fun h => hp h.symm
        simp only [Matrix.single_apply, hp', and_false, ite_false, ite_self])]
  simp only [Matrix.single_apply, true_and, ite_true]

/-- T1c: entrywise action of the Kronecker product of two indicator Kraus maps. -/
theorem kron_indKraus_apply (FA : ι → α) (DA : ι → κ) (FB : ιB → αB) (DB : ιB → κB)
    (X : CMatrix (ι × ιB)) (sa : α) (ta : αB) (sa' : α) (ta' : αB) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus FA DA)) (MatrixMap.ofKraus (indKraus FB DB))
      X (sa, ta) (sa', ta') =
      ∑ ia : ι, ∑ ia' : ι, ∑ ib : ιB, ∑ ib' : ιB,
        (if FA ia = sa ∧ FB ib = ta ∧ FA ia' = sa' ∧ FB ib' = ta' ∧ DA ia = DA ia' ∧
          DB ib = DB ib' then X (ia, ib) (ia', ib') else 0) := by
  change (∑ j : ιB, ∑ j' : ιB, ∑ i : ι, ∑ i' : ι,
      X (i, j) (i', j') * MatrixMap.ofKraus (indKraus FA DA) (Matrix.single i i' (1 : ℂ)) sa sa' *
        MatrixMap.ofKraus (indKraus FB DB) (Matrix.single j j' (1 : ℂ)) ta ta') = _
  simp only [ofKraus_indKraus_single]
  rw [sum_four_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ =>
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j' _ => ?_))))
  by_cases hPA : FA i = sa ∧ FA i' = sa' ∧ DA i = DA i'
  · by_cases hPB : FB j = ta ∧ FB j' = ta' ∧ DB j = DB j'
    · have hP : FA i = sa ∧ FB j = ta ∧ FA i' = sa' ∧ FB j' = ta' ∧ DA i = DA i' ∧ DB j = DB j' :=
        ⟨hPA.1, hPB.1, hPA.2.1, hPB.2.1, hPA.2.2, hPB.2.2⟩
      simp only [ite_eq_left hPA, ite_eq_left hPB, mul_one, ite_eq_left hP]
    · have hP : ¬ (FA i = sa ∧ FB j = ta ∧ FA i' = sa' ∧ FB j' = ta' ∧ DA i = DA i' ∧
          DB j = DB j') := fun hp => hPB ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩
      simp only [ite_eq_left hPA, ite_eq_right hPB, mul_zero, ite_eq_right hP]
  · have hP : ¬ (FA i = sa ∧ FB j = ta ∧ FA i' = sa' ∧ FB j' = ta' ∧ DA i = DA i' ∧
        DB j = DB j') := fun hp => hPA ⟨hp.1, hp.2.2.1, hp.2.2.2.2.1⟩
    simp only [ite_eq_right hPA, mul_zero, zero_mul, ite_eq_right hP]

/-- T1d: the same on a rank-one (cross) matrix. -/
theorem kron_indKraus_cross (FA : ι → α) (DA : ι → κ) (FB : ιB → αB) (DB : ιB → κB)
    (ψ χ : ι × ιB → ℂ) (sa : α) (ta : αB) (sa' : α) (ta' : αB) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus FA DA)) (MatrixMap.ofKraus (indKraus FB DB))
      (Matrix.of fun p p' => ψ p * star (χ p')) (sa, ta) (sa', ta') =
      ∑ ia : ι, ∑ ia' : ι, ∑ ib : ιB, ∑ ib' : ιB,
        (if FA ia = sa ∧ FB ib = ta ∧ FA ia' = sa' ∧ FB ib' = ta' ∧ DA ia = DA ia' ∧
          DB ib = DB ib' then ψ (ia, ib) * star (χ (ia', ib')) else 0) := by
  rw [kron_indKraus_apply]
  simp only [Matrix.of_apply]

end Generic

end

end Decoupling.LOCC

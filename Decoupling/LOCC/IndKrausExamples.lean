import Decoupling.LOCC.IndKraus

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {α ι κ αB ιB κB : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype αB] [DecidableEq αB] [Fintype ιB] [DecidableEq ιB]
  [Fintype κB] [DecidableEq κB]

/-- Indicator Kraus operators: `K_d s i = 1` exactly when `F i = s` and `D i = d`. -/
example (F : ι → α) (D : ι → κ) :
    indKraus F D = fun d => Matrix.of fun s i => if F i = s ∧ D i = d then (1 : ℂ) else 0 := rfl

/-- Entry of an indicator Kraus operator. -/
example (F : ι → α) (D : ι → κ) (d : κ) (s : α) (i : ι) :
    indKraus F D d s i = if F i = s ∧ D i = d then (1 : ℂ) else 0 := rfl

/-- T1a: when `(F, D)` is injective the indicator Kraus stack is an isometry. -/
example (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) :
    MatrixMap.krausAdjoint (indKraus F D) 1 = 1 :=
  krausAdjoint_indKraus F D h

/-- The channel with the indicator Kraus operators. -/
example (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) : Channel ι α :=
  indKrausChannel F D h

/-- The underlying matrix map of the indicator channel. -/
example (F : ι → α) (D : ι → κ)
    (h : Function.Injective (fun i : ι => (F i, D i))) :
    (indKrausChannel F D h).map = MatrixMap.ofKraus (indKraus F D) :=
  indKrausChannel_map F D h

/-- T1b: entrywise action of one indicator Kraus map (no injectivity needed). -/
example (F : ι → α) (D : ι → κ) (X : CMatrix ι) (s s' : α) :
    MatrixMap.ofKraus (indKraus F D) X s s' =
      ∑ i : ι, ∑ i' : ι,
        (if F i = s ∧ F i' = s' ∧ D i = D i' then X i i' else 0) :=
  ofKraus_indKraus_apply F D X s s'

/-- T1c: entrywise action of the Kronecker product of two indicator Kraus maps. -/
example (FA : ι → α) (DA : ι → κ) (FB : ιB → αB) (DB : ιB → κB)
    (X : CMatrix (ι × ιB)) (sa : α) (ta : αB) (sa' : α) (ta' : αB) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus FA DA)) (MatrixMap.ofKraus (indKraus FB DB))
      X (sa, ta) (sa', ta') =
      ∑ ia : ι, ∑ ia' : ι, ∑ ib : ιB, ∑ ib' : ιB,
        (if FA ia = sa ∧ FB ib = ta ∧ FA ia' = sa' ∧ FB ib' = ta' ∧ DA ia = DA ia' ∧
          DB ib = DB ib' then X (ia, ib) (ia', ib') else 0) :=
  kron_indKraus_apply FA DA FB DB X sa ta sa' ta'

/-- T1d: the same on a rank-one (cross) matrix. -/
example (FA : ι → α) (DA : ι → κ) (FB : ιB → αB) (DB : ιB → κB)
    (ψ χ : ι × ιB → ℂ) (sa : α) (ta : αB) (sa' : α) (ta' : αB) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus FA DA)) (MatrixMap.ofKraus (indKraus FB DB))
      (Matrix.of fun p p' => ψ p * star (χ p')) (sa, ta) (sa', ta') =
      ∑ ia : ι, ∑ ia' : ι, ∑ ib : ιB, ∑ ib' : ιB,
        (if FA ia = sa ∧ FB ib = ta ∧ FA ia' = sa' ∧ FB ib' = ta' ∧ DA ia = DA ia' ∧
          DB ib = DB ib' then ψ (ia, ib) * star (χ (ia', ib')) else 0) :=
  kron_indKraus_cross FA DA FB DB ψ χ sa ta sa' ta'

/-- Regression: with no discarded register (`κ = PUnit`) and `F` the identity on
two levels, the indicator Kraus operator is the identity matrix. -/
example : indKraus (fun i : Fin 2 => i) (fun _ : Fin 2 => PUnit.unit) PUnit.unit = 1 := by
  ext s i
  simp only [indKraus, Matrix.one_apply]
  by_cases h : s = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Regression: in the same situation the indicator Kraus map is the identity
channel on matrices: the entrywise formula of `ofKraus_indKraus_apply` returns
the entry `X s s'`. -/
example (X : CMatrix (Fin 2)) :
    MatrixMap.ofKraus (indKraus (fun i : Fin 2 => i) (fun _ : Fin 2 => PUnit.unit)) X = X := by
  ext s s'
  rw [ofKraus_indKraus_apply]
  fin_cases s <;> fin_cases s' <;> simp [Fin.sum_univ_two]

end

end Decoupling.LOCC

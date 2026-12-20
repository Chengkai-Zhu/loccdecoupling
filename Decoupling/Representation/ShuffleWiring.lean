import Decoupling.Representation.ShufflePacking

/-!
# Coherent wiring identity for the physical vacancy decoder

On supported control packets the two laboratories implement exactly the
same rectangular success operator as the support-space decoder, followed
by embedding into the full bipartite space.
-/

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation
noncomputable section

variable {a b L K : Type} {r s h M : ℕ}

private theorem splitSites_append (x : Fin s → a) (u : TensorPower a h) :
    tensorPowerEquiv _ ((splitSites a s h).symm (x,u)) =
      Fin.append x (tensorPowerEquiv _ u) := by
  change tensorPowerEquiv _ ((tensorPowerEquiv _).symm
    (Fin.appendEquiv s h (x,tensorPowerEquiv _ u))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem physicalSupport_split (E : Matrix (a × b) (Fin r) ℂ)
    (x : Fin s → a) (u : TensorPower a h) (y : Fin s → b) (v : TensorPower b h)
    (i : Word r s) (j : Word r h) :
    physicalSupport (s+h) E ((splitSites a s h).symm (x,u), (splitSites b s h).symm (y,v))
      (Fin.appendEquiv s h (i,j)) =
    (∏ t, E (x t,y t) (i t)) * physicalSupport h E (u,v) j := by
  simp [physicalSupport_apply, splitSites_append, Fin.prod_univ_add, Fin.appendEquiv_apply]

private theorem vacancy_append (J : Matrix (Word r h × K) (Fin M) ℂ)
    (i : Word r s) (j : Word r h) (k : K) (l : Fin M) (z : Word r s) :
    vacancyDecoder s J (Fin.appendEquiv s h (i,j),k) (l,z) =
      J (j,k) l * (1 : CMatrix _) i z := by
  let e := Fin.appendEquiv (α := Fin r) s h
  change J ((e.symm (e (i,j))).2,k) l * (1 : CMatrix _) (e.symm (e (i,j))).1 z = _
  rw [Equiv.symm_apply_apply]

variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem physical_vacancy (E : Matrix (a × b) (Fin r) ℂ)
    (J : Matrix (Word r h × K) (Fin M) ℂ)
    (x : Fin s → a) (u : TensorPower a h) (y : Fin s → b) (v : TensorPower b h)
    (k : K) (l : Fin M) (z : Word r s) :
    (Matrix.kronecker (physicalSupport (s+h) E) (1 : CMatrix K) * vacancyDecoder s J)
      (((splitSites a s h).symm (x,u), (splitSites b s h).symm (y,v)),k) (l,z) =
    (Matrix.kronecker (physicalSupport h E) (1 : CMatrix K) * J) ((u,v),k) l *
      (∏ t, E (x t,y t) (z t)) := by
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (Fin.appendEquiv (α := Fin r) s h).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [physicalSupport_split, vacancy_append, Matrix.one_apply, apply_ite, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype L] in
theorem packing_intertwines (s : ℕ) (m : TensorPower b h ↪ L)
    (E : Matrix (a × b) (Fin r) ℂ) (J : Matrix (Word r h × K) (Fin M) ℂ) :
    movedDecoder (Fin s → b) (alicePacking s m E J) * controlEmbedding E s M =
      Matrix.kronecker (Matrix.kronecker (1 : CMatrix (TensorPower a (s+h))) (bobPacking s m))
        (1 : CMatrix K) * (Matrix.kronecker (physicalSupport (s+h) E) (1 : CMatrix K) *
          vacancyDecoder s J) := by
  ext ⟨⟨w,f,y⟩,k⟩ ⟨l,z⟩
  obtain ⟨⟨x,u⟩,rfl⟩ := (splitSites a s h).symm.surjective w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hf : ∃ v, f = m v
  · obtain ⟨v,rfl⟩ := hf
    simp [movedDecoder, Matrix.kronecker, Fintype.sum_prod_type, alicePacking_data,
      controlEmbedding_apply, bobPacking_data, Matrix.one_apply, apply_ite, ite_mul]
    exact (physical_vacancy E J x u y v k l z).symm
  · push Not at hf
    simp [movedDecoder, Matrix.kronecker, alicePacking_flag s m f hf,
      bobPacking_flag s m f hf]

end
end Decoupling.Representation

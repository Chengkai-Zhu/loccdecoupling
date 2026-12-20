import Decoupling.LOCC.SchmidtClass

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.LOCC

section Examples

/-- A single product Kraus pair cannot increase the Schmidt rank. -/
example (K : Matrix (Fin 2) (Fin 3) ℂ) (L : Matrix (Fin 2) (Fin 3) ℂ)
    (v : Fin 3 × Fin 3 → ℂ) :
    schmidtRank (fun x : Fin 2 × Fin 2 =>
      ∑ i : Fin 3, ∑ j : Fin 3, K x.1 i * L x.2 j * v (i, j)) ≤
      schmidtRank v :=
  schmidtRank_le_bilocal K L v

/-- Regression: the Schmidt rank of a product vector is at most one. -/
example (u w : Fin 3 → ℂ) :
    schmidtRank (fun x : Fin 3 × Fin 3 => u x.1 * w x.2) ≤ 1 := by
  have h := schmidtRank_le_bilocal (Matrix.of fun i (_ : Unit) => u i)
    (Matrix.of fun j (_ : Unit) => w j)
    (fun x : Unit × Unit => if x.1 = x.2 then (1 : ℂ) else 0)
  rw [schmidtRank_identity] at h
  simpa using h

/-- Regression: the two-qubit maximally entangled amplitude has Schmidt rank two. -/
example :
    schmidtRank (fun x : Fin 2 × Fin 2 => if x.1 = x.2 then (1 : ℂ) else 0) = 2 := by
  rw [schmidtRank_identity]
  rfl

/-- Regression: the zero amplitude has Schmidt rank zero. -/
example : schmidtRank (fun (_ : Fin 2 × Fin 2) => (0 : ℂ)) = 0 :=
  schmidtRank_zero

/-- A nonnegative multiple of one rank-one term of small Schmidt rank is in the class. -/
example (D : ℕ) (c : ℝ) (v : Fin 2 × Fin 2 → ℂ) (hc : 0 ≤ c) (hv : schmidtRank v ≤ D) :
    SchmidtClass D (c • rankOneMatrix v) :=
  SchmidtClass.smul_rankOne D c v hc hv

/-- Scaling by a nonnegative constant preserves membership. -/
example (D : ℕ) (c : ℝ) {X : CMatrix (Fin 2 × Fin 2)} (hc : 0 ≤ c)
    (hX : SchmidtClass D X) : SchmidtClass D (c • X) :=
  hX.smul hc

/-- The zero operator is in every class. -/
example (D : ℕ) : SchmidtClass D (0 : CMatrix (Fin 2 × Fin 2)) :=
  SchmidtClass.zero D

/-- The class is closed under addition. -/
example (D : ℕ) {X Y : CMatrix (Fin 2 × Fin 2)} (hX : SchmidtClass D X)
    (hY : SchmidtClass D Y) : SchmidtClass D (X + Y) :=
  hX.add hY

/-- The class is closed under finite sums over an arbitrary finite index. -/
example (D : ℕ) (ι : Type) [Fintype ι] (F : ι → CMatrix (Fin 2 × Fin 2))
    (hF : ∀ i, SchmidtClass D (F i)) : SchmidtClass D (∑ i, F i) :=
  SchmidtClass.sum F hF

/-- Product Kraus families preserve the class. -/
example (D : ℕ) (KA : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (KB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {X : CMatrix (Fin 3 × Fin 2)}
    (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron (MatrixMap.ofKraus KA) (MatrixMap.ofKraus KB) X) :=
  SchmidtClass.kron_ofKraus KA KB hX

/-- Every product of completely positive trace-nonincreasing maps preserves the class. -/
example (D : ℕ) (Φ : Channel (Fin 3) (Fin 2)) (Ψ : Channel (Fin 2) (Fin 2))
    {X : CMatrix (Fin 3 × Fin 2)} (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron Φ.map Ψ.map X) :=
  SchmidtClass.kron
    (MatrixMap.traceNonincreasingCP_of_tracePreserving Φ.completelyPositive Φ.tracePreserving)
    (MatrixMap.traceNonincreasingCP_of_tracePreserving Ψ.completelyPositive Ψ.tracePreserving) hX

/-- Every adaptive multi-round LOCC realization preserves the class, whatever the
parties do at each round. -/
example (D : ℕ) (P : MultiRoundLOCC (Fin 3) (Fin 2) (Fin 2) (Fin 2))
    {X : CMatrix (Fin 3 × Fin 2)} (hX : SchmidtClass D X) :
    SchmidtClass D (P.realization.map X) :=
  P.schmidtClass_realization D hX

/-- Regression: a concrete adaptive tree with a nontrivial three-outcome Alice
instrument followed by a two-outcome Bob instrument really lands in the class for
`D = 1` on a product input. -/
example (u w : Fin 2 → ℂ)
    (M : FiniteInstrument (Fin 2) (Fin 2) (Fin 3))
    (N : FiniteInstrument (Fin 2) (Fin 2) Bool)
    (A : Channel (Fin 2) (Fin 3)) (B : Channel (Fin 2) (Fin 2)) :
    SchmidtClass 1
      ((MultiRoundLOCC.alice M (fun _ => 0) fun _ =>
        MultiRoundLOCC.bob N (fun _ => 0) fun _ => MultiRoundLOCC.terminal A B).realization.map
        (rankOneMatrix (fun x : Fin 2 × Fin 2 => u x.1 * w x.2))) := by
  apply MultiRoundLOCC.schmidtClass_realization
  have h := schmidtRank_le_bilocal (Matrix.of fun i (_ : Unit) => u i)
    (Matrix.of fun j (_ : Unit) => w j)
    (fun x : Unit × Unit => if x.1 = x.2 then (1 : ℂ) else 0)
  rw [schmidtRank_identity] at h
  simpa using SchmidtClass.smul_rankOne 1 1 (fun x : Fin 2 × Fin 2 => u x.1 * w x.2) (by norm_num)
    (by simpa using h)

end Examples

end Decoupling.LOCC

import Decoupling.LOCC.FlagLeaves

/-! # Regression suite for `Decoupling.LOCC.FlagLeaves` -/
open scoped BigOperators ComplexOrder MatrixOrder unitInterval NNReal ProbabilityTheory Topology

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

noncomputable section

/-- See `injective_leafOutA_leafDump`. -/
example {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (y z : Fin n → Fin 2) (hA : Function.Injective (fun a : LeafLabel n b => (routeFA e y z a, routeD Tin Tres a))) : Function.Injective (fun a : Prod (QutritString n) (BellHalf b) => (leafOutA e y z a, leafDump Tin Tres a)) :=
  injective_leafOutA_leafDump e y z hA

/-- See `injective_leafOutB_leafDump`. -/
example {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (y z : Fin n → Fin 2) (hB : Function.Injective (fun a : LeafLabel n b => (routeFB e y z a, routeD Tin Tres a))) : Function.Injective (fun a : Prod (QutritString n) (BellHalf b) => (leafOutB e y z a, leafDump Tin Tres a)) :=
  injective_leafOutB_leafDump e y z hB

/-- See `kron_leaf_flagged`. -/
example {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (x y z : Fin n → Fin 2) (_hTin : ∀ t ∈ Tin, x t = 1) (_hcard : Tin.card + Tres.card = S.card) (hc : (((flagCoefficient x : ℝ) : ℂ) * ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) * star (((flagCoefficient x : ℝ) : ℂ) * ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) = (2 : ℂ) ^ (-((bellFlagCount x + b : ℕ) : ℤ))) (hkron : ∀ (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)))) (sa ta sa' ta' : QutritString n), MatrixMap.kron (MatrixMap.ofKraus (indKraus (leafOutA e y z) (leafDump Tin Tres))) (MatrixMap.ofKraus (indKraus (leafOutB e y z) (leafDump Tin Tres))) X (sa, ta) (sa', ta') = ∑ ia : Prod (QutritString n) (BellHalf b), ∑ ia' : Prod (QutritString n) (BellHalf b), ∑ ib : Prod (QutritString n) (BellHalf b), ∑ ib' : Prod (QutritString n) (BellHalf b), (if leafOutA e y z ia = sa ∧ leafOutB e y z ib = ta ∧ leafOutA e y z ia' = sa' ∧ leafOutB e y z ib' = ta' ∧ leafDump Tin Tres ia = leafDump Tin Tres ia' ∧ leafDump Tin Tres ib = leafDump Tin Tres ib' then X (ia, ib) (ia', ib') else 0)) (hmain : MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres))) (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres))) (rankOneMatrix (fun a : LeafLabel n b × LeafLabel n b => if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0)) = (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) • Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p')) : MatrixMap.kron (MatrixMap.ofKraus (indKraus (leafOutA e y z) (leafDump Tin Tres))) (MatrixMap.ofKraus (indKraus (leafOutB e y z) (leafDump Tin Tres))) (rankOneMatrix (flaggedBellAmp n x b)) = rankOneMatrix (fun p : QutritString n × QutritString n => sectorPureAmp y z S (labelEquiv n p)) :=
  kron_leaf_flagged e x y z _hTin _hcard hc hkron hmain

end

end Decoupling.LOCC

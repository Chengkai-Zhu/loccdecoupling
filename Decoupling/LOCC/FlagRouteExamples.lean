import Decoupling.LOCC.FlagRoute

/-! # Regression suite for `Decoupling.LOCC.FlagRoute` -/
open scoped BigOperators ComplexOrder MatrixOrder unitInterval NNReal ProbabilityTheory Topology

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

noncomputable section

variable {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
  (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))

/-- See `injective_routeFA_routeD`. -/
example (y z : Fin n → Fin 2) : Function.Injective (fun a : LeafLabel n b => (routeFA e y z a, routeD Tin Tres a)) :=
  injective_routeFA_routeD e y z

/-- See `injective_routeFB_routeD`. -/
example (y z : Fin n → Fin 2) : Function.Injective (fun a : LeafLabel n b => (routeFB e y z a, routeD Tin Tres a)) :=
  injective_routeFB_routeD e y z

open scoped Classical in
/-- See `sum_route_structure`. -/
example (x y z : Fin n → Fin 2) (hTin : ∀ t ∈ Tin, x t = 1) (d : LeafLabel n b) (s t : Fin n → Fin 3) : (∑ a : LeafLabel n b, (if labelFlags a.1 = x ∧ routeFA e y z a = s ∧ routeFB e y z a = t ∧ routeD Tin Tres a = d then (1 : ℂ) else 0)) = if sectorOK y z S s t ∧ dumpOK x Tin Tres d then 1 else 0 :=
  sum_route_structure e x y z hTin d s t

open scoped Classical in
/-- See `sum_dumpOK`. -/
example (x : Fin n → Fin 2) (Tin : Finset (Fin n)) (Tres : Finset (Fin b)) (hTin : ∀ t ∈ Tin, x t = 1) : (∑ d : LeafLabel n b, if dumpOK x Tin Tres d then (1 : ℂ) else 0) = (2 : ℂ) ^ (((bellFlagCount x - Tin.card) + (b - Tres.card) : ℕ) : ℤ) :=
  sum_dumpOK x Tin Tres hTin

open scoped Classical in
/-- See `sectorPureAmp_eq`. -/
example (y z : Fin n → Fin 2) (S : Finset (Fin n)) (hS : ∀ i ∈ S, y i = 1) (p : (Fin n → Fin 3) × (Fin n → Fin 3)) : sectorPureAmp y z S p = if sectorOK y z S p.1 p.2 then (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ S.card else 0 :=
  sectorPureAmp_eq y z S hS p

/-- See `kron_route_flagged_of_hK`. -/
example (x y z : Fin n → Fin 2) (hTin : ∀ t ∈ Tin, x t = 1) (hcard : Tin.card + Tres.card = S.card) (hS : ∀ i ∈ S, y i = 1) (hK : ∀ (ψ χ : LeafLabel n b × LeafLabel n b → ℂ) (p p' : (Fin n → Fin 3) × (Fin n → Fin 3)), MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres))) (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres))) (Matrix.of fun a a' => ψ a * star (χ a')) p p' = ∑ ia : LeafLabel n b, ∑ ia' : LeafLabel n b, ∑ ib : LeafLabel n b, ∑ ib' : LeafLabel n b, (if routeFA e y z ia = p.1 ∧ routeFB e y z ib = p.2 ∧ routeFA e y z ia' = p'.1 ∧ routeFB e y z ib' = p'.2 ∧ routeD Tin Tres ia = routeD Tin Tres ia' ∧ routeD Tin Tres ib = routeD Tin Tres ib' then ψ (ia, ib) * star (χ (ia', ib')) else 0)) : MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres))) (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres))) (rankOneMatrix fun a : LeafLabel n b × LeafLabel n b => if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0) = (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) • Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p') :=
  kron_route_flagged_of_hK e x y z hTin hcard hS hK

end

end Decoupling.LOCC

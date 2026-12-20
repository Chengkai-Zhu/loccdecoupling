import Decoupling.LOCC.SectorStates2
import Decoupling.LOCC.IndKraus
import Decoupling.LOCC.FlagRoute

/-!
# The routed leaves on the tensor-power types

The leaves of `FlagRoute` in the coordinates of the tensor-power types: through
`tensorPowerEquiv`, Alice's register `QutritString n × BellHalf b` is
`LeafLabel n b`. The module proves that the two leaves send the normalised
flagged input `|φ_x⟩ ⊗ Φ_b` to the pure output state of the outcome `(y, z)`.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n b : ℕ} {S Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
  (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
/-- Function-label coordinates of one laboratory's register. -/
def leafCoords (n b : ℕ) : Prod (QutritString n) (BellHalf b) ≃ LeafLabel n b :=
  (tensorPowerEquiv n).prodCongr (tensorPowerEquiv b)

/-- Alice's leaf output. -/
def leafOutA {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) : QutritString n :=
  (tensorPowerEquiv n).symm (routeFA e y z (leafCoords n b a))

/-- Bob's leaf output. -/
def leafOutB {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) : QutritString n :=
  (tensorPowerEquiv n).symm (routeFB e y z (leafCoords n b a))

/-- The discarded register of a leaf. -/
def leafDump {n b : ℕ} (Tin : Finset (Fin n)) (Tres : Finset (Fin b))
    (a : Prod (QutritString n) (BellHalf b)) : LeafLabel n b :=
  routeD Tin Tres (leafCoords n b a)

/-! ### Coordinate facts (all definitional) -/

/-- The coordinate change on one laboratory's register, componentwise. -/
private theorem leafCoords_apply (n b : ℕ) (a : Prod (QutritString n) (BellHalf b)) :
    leafCoords n b a = (tensorPowerEquiv n a.1, tensorPowerEquiv b a.2) := rfl

/-- The inverse coordinate change, componentwise. -/
private theorem leafCoords_symm_apply (n b : ℕ) (u : LeafLabel n b) :
    (leafCoords n b).symm u = ((tensorPowerEquiv n).symm u.1, (tensorPowerEquiv b).symm u.2) := rfl

/-- The coordinate change on a pair of registers, componentwise. -/
private theorem labelEquiv_apply (n : ℕ) (p : QutritString n × QutritString n) :
    labelEquiv n p = (tensorPowerEquiv n p.1, tensorPowerEquiv n p.2) := rfl

/-- Alice's leaf output, read in labels. -/
private theorem leafOutA_eq_iff {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : Prod (QutritString n) (BellHalf b)) (s : QutritString n) :
    leafOutA e y z a = s ↔ routeFA e y z (leafCoords n b a) = tensorPowerEquiv n s :=
  Equiv.symm_apply_eq _

/-- Bob's leaf output, read in labels. -/
private theorem leafOutB_eq_iff {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : Prod (QutritString n) (BellHalf b)) (s : QutritString n) :
    leafOutB e y z a = s ↔ routeFB e y z (leafCoords n b a) = tensorPowerEquiv n s :=
  Equiv.symm_apply_eq _

/-- The flags of a tensor-power string are the flags of its label. -/
private theorem stringFlags_tensorPowerEquiv_symm (n : ℕ) (u : Fin n → Fin 3) :
    stringFlags ((tensorPowerEquiv n).symm u) = labelFlags u := by
  funext t
  show qutritFlag (tensorPowerEquiv n ((tensorPowerEquiv n).symm u) t) = qutritFlag (u t)
  rw [Equiv.apply_symm_apply]

open scoped Classical in
/-- Reindex a sum over one laboratory's register along the coordinate change. -/
private theorem sum_leafCoords {n b : ℕ} {M : Type} [AddCommMonoid M]
    (F : Prod (QutritString n) (BellHalf b) → M) :
    (∑ ia : Prod (QutritString n) (BellHalf b), F ia) =
    (∑ u : LeafLabel n b, F ((leafCoords n b).symm u)) :=
  (Equiv.sum_comp (leafCoords n b).symm F).symm

open scoped Classical in
/-- The flagged input amplitude in label coordinates. -/
private theorem flaggedBellAmp_leafCoords {n b : ℕ} (x : Fin n → Fin 2) (u v : LeafLabel n b) :
    flaggedBellAmp n x b ((leafCoords n b).symm u, (leafCoords n b).symm v) =
      (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) *
        (if labelFlags u.1 = x ∧ u = v then (1 : ℂ) else 0) := by
  rw [flaggedBellAmp_eq]
  have hstr : stringFlags ((leafCoords n b).symm u).1 = x ↔ labelFlags u.1 = x := by
    show stringFlags ((tensorPowerEquiv n).symm u.1) = x ↔ _
    rw [stringFlags_tensorPowerEquiv_symm]
  have heq : (leafCoords n b).symm u = (leafCoords n b).symm v ↔ u = v :=
    (leafCoords n b).symm.apply_eq_iff_eq
  simp only [hstr, heq]

/-- T6b1 -/
theorem injective_leafOutA_leafDump {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2)
    (hA : Function.Injective (fun a : LeafLabel n b => (routeFA e y z a, routeD Tin Tres a))) :
    Function.Injective (fun a : Prod (QutritString n) (BellHalf b) =>
      (leafOutA e y z a, leafDump Tin Tres a)) := by
  intro a a' h
  have h1 : routeFA e y z (leafCoords n b a) = routeFA e y z (leafCoords n b a') :=
    (tensorPowerEquiv n).symm.injective (congrArg Prod.fst h)
  have h2 : routeD Tin Tres (leafCoords n b a) = routeD Tin Tres (leafCoords n b a') :=
    congrArg Prod.snd h
  have h' : (routeFA e y z (leafCoords n b a), routeD Tin Tres (leafCoords n b a)) =
      (routeFA e y z (leafCoords n b a'), routeD Tin Tres (leafCoords n b a')) := by
    rw [h1, h2]
  exact (leafCoords n b).injective (hA h')

/-- T6b2 -/
theorem injective_leafOutB_leafDump {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2)
    (hB : Function.Injective (fun a : LeafLabel n b => (routeFB e y z a, routeD Tin Tres a))) :
    Function.Injective (fun a : Prod (QutritString n) (BellHalf b) =>
      (leafOutB e y z a, leafDump Tin Tres a)) := by
  intro a a' h
  have h1 : routeFB e y z (leafCoords n b a) = routeFB e y z (leafCoords n b a') :=
    (tensorPowerEquiv n).symm.injective (congrArg Prod.fst h)
  have h2 : routeD Tin Tres (leafCoords n b a) = routeD Tin Tres (leafCoords n b a') :=
    congrArg Prod.snd h
  have h' : (routeFB e y z (leafCoords n b a), routeD Tin Tres (leafCoords n b a)) =
      (routeFB e y z (leafCoords n b a'), routeD Tin Tres (leafCoords n b a')) := by
    rw [h1, h2]
  exact (leafCoords n b).injective (hB h')

/-! ### T6b3

DEVIGATION FROM SPEC: the hypothesis `hmain` of SPEC (T5m inlined) reads

    (hmain :
      MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
        (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
        (Matrix.of fun (a : LeafLabel n b × LeafLabel n b) (a' : LeafLabel n b × LeafLabel n b) =>
          if labelFlags a.1.1 = x ∧ a = a' then (1 : ℂ) else 0) =
        (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) •
          Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p'))

Its input matrix is the *diagonal* projector onto the flag sector. Pushed through
`∑ d, K d X K dᴴ`, a diagonal input gives a diagonal output (the entry at `(p, p')`
forces `p = p'`), while the right side `2^k • |amp⟩⟨amp|` is not diagonal in general
(e.g. `n = 2`, Bell pair on slot 0). So that hypothesis is false, and it is also too
weak to imply the conclusion: the tensor-side sum carries the cross terms
`ψ (u, v) * star (ψ (u', v'))` with `ψ a = [labelFlags a.1 = x ∧ a.1 = a.2]`.
Below, `hmain` is repaired by taking as input the unnormalised flagged input
`rankOneMatrix ψ`, i.e. the same statement in label coordinates. -/

open scoped Classical in
/-- Certificate that SPEC's original `hmain` input (the diagonal projector)
produces a diagonal output, whereas `|amp⟩⟨amp|` is not diagonal in general. -/
private theorem kron_route_diagonal_input_apply {n b : ℕ} {S : Finset (Fin n)}
    {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})) (y z x : Fin n → Fin 2)
    {p p' : (Fin n → Fin 3) × (Fin n → Fin 3)} (hne : p ≠ p') :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
      (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
      (Matrix.of fun (a : LeafLabel n b × LeafLabel n b) (a' : LeafLabel n b × LeafLabel n b) =>
        if labelFlags a.1.1 = x ∧ a = a' then (1 : ℂ) else 0) p p' = 0 := by
  rw [kron_indKraus_apply]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun a' _ =>
    Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun b' _ => ?_))))
  rw [Matrix.of_apply]
  by_cases h : routeFA e y z a = p.1 ∧ routeFB e y z b = p.2 ∧ routeFA e y z a' = p'.1 ∧
    routeFB e y z b' = p'.2 ∧ routeD Tin Tres a = routeD Tin Tres a' ∧ routeD Tin Tres b = routeD Tin Tres b'
  · by_cases hab : (a, b) = (a', b')
    · have ha : a = a' := congrArg Prod.fst hab
      have hb : b = b' := congrArg Prod.snd hab
      exact absurd (Prod.ext (h.1.symm.trans ((congrArg (routeFA e y z) ha).trans h.2.2.1))
        (h.2.1.symm.trans ((congrArg (routeFB e y z) hb).trans h.2.2.2.1))) hne
    · simp only [hab, and_false, ite_false, ite_self]
  · simp only [h, ite_false]

/-- T6b3: the leaves on the tensor-power types send the normalised flagged
input to the pure output state of the outcome `(y, z)`.  The hypotheses
`hTin` and `hcard` are only needed to supply `hmain` (they are T5m's
hypotheses), which is why the unused-variable linter is silenced here. -/
theorem kron_leaf_flagged {n b : ℕ} {S : Finset (Fin n)} {Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)} (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (x y z : Fin n → Fin 2) (_hTin : ∀ t ∈ Tin, x t = 1) (_hcard : Tin.card + Tres.card = S.card)
    (hc : (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) *
      star (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) =
      (2 : ℂ) ^ (-((bellFlagCount x + b : ℕ) : ℤ)))
    (hkron : ∀ (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b))
          (Prod (QutritString n) (BellHalf b))))
        (sa ta sa' ta' : QutritString n),
      MatrixMap.kron (MatrixMap.ofKraus (indKraus (leafOutA e y z) (leafDump Tin Tres)))
        (MatrixMap.ofKraus (indKraus (leafOutB e y z) (leafDump Tin Tres))) X (sa, ta) (sa', ta') =
      ∑ ia : Prod (QutritString n) (BellHalf b), ∑ ia' : Prod (QutritString n) (BellHalf b),
        ∑ ib : Prod (QutritString n) (BellHalf b), ∑ ib' : Prod (QutritString n) (BellHalf b),
        (if leafOutA e y z ia = sa ∧ leafOutB e y z ib = ta ∧ leafOutA e y z ia' = sa' ∧
          leafOutB e y z ib' = ta' ∧ leafDump Tin Tres ia = leafDump Tin Tres ia' ∧
          leafDump Tin Tres ib = leafDump Tin Tres ib' then X (ia, ib) (ia', ib') else 0))
    (hmain :
      MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
        (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
        (rankOneMatrix (fun a : LeafLabel n b × LeafLabel n b =>
          if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0)) =
        (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) •
          Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p')) :
    MatrixMap.kron (MatrixMap.ofKraus (indKraus (leafOutA e y z) (leafDump Tin Tres)))
      (MatrixMap.ofKraus (indKraus (leafOutB e y z) (leafDump Tin Tres)))
      (rankOneMatrix (flaggedBellAmp n x b)) =
      rankOneMatrix (fun p : QutritString n × QutritString n => sectorPureAmp y z S (labelEquiv n p)) := by
  classical
  ext ⟨sa, ta⟩ ⟨sa', ta'⟩
  -- the entry of `hmain` at the label coordinates of the output strings
  have hentry : MatrixMap.kron (MatrixMap.ofKraus (indKraus (routeFA e y z) (routeD Tin Tres)))
      (MatrixMap.ofKraus (indKraus (routeFB e y z) (routeD Tin Tres)))
      (rankOneMatrix (fun a : LeafLabel n b × LeafLabel n b =>
        if labelFlags a.1.1 = x ∧ a.1 = a.2 then (1 : ℂ) else 0))
      (tensorPowerEquiv n sa, tensorPowerEquiv n ta) (tensorPowerEquiv n sa', tensorPowerEquiv n ta') =
      ((2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) •
        Matrix.of fun p p' => sectorPureAmp y z S p * star (sectorPureAmp y z S p'))
        (tensorPowerEquiv n sa, tensorPowerEquiv n ta) (tensorPowerEquiv n sa', tensorPowerEquiv n ta') := by
    rw [hmain]
  rw [kron_indKraus_apply] at hentry
  simp only [rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hentry
  rw [hkron (rankOneMatrix (flaggedBellAmp n x b)) sa ta sa' ta']
  simp only [rankOneMatrix_apply, sum_leafCoords, leafOutA_eq_iff, leafOutB_eq_iff, leafDump,
    Equiv.apply_symm_apply, flaggedBellAmp_leafCoords]
  -- pull the normalisation factor out of each term
  have hterm : ∀ (P : Prop) [Decidable P] (A B : ℂ),
      (if P then (((flagCoefficient x : ℝ) : ℂ) *
            ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) * A *
          star ((((flagCoefficient x : ℝ) : ℂ) *
            ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) * B)
        else 0) =
      ((((flagCoefficient x : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) *
        star (((flagCoefficient x : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹)) *
      (if P then A * star B else 0) := by
    intro P _ A B
    by_cases h : P
    · simp only [h, ite_true, star_mul]
      ring
    · simp only [h, ite_false, mul_zero]
  simp only [hterm]
  -- pull the constant out of the quadruple sum
  have hpull : ∀ (c : ℂ) (F : LeafLabel n b → LeafLabel n b → LeafLabel n b → LeafLabel n b → ℂ),
      (∑ u, ∑ u', ∑ v, ∑ v', c * F u u' v v') = c * ∑ u, ∑ u', ∑ v, ∑ v', F u u' v v' := by
    intro c F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
  rw [hpull, hentry]
  have h2 : (2 : ℂ) ^ (((bellFlagCount x + b : ℕ) : ℤ)) ≠ 0 := by
    exact zpow_ne_zero _ (by norm_num)
  rw [hc, zpow_neg, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  simp only [labelEquiv_apply]


end

end Decoupling.LOCC

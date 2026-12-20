import Decoupling.Entanglement.Icosahedral

/-!
# Regression checks for the icosahedral PPT bound-entangled example

Concrete entries of the rotation data, the projector ranks and trace, the
`1/45` overlap, the separability threshold, and the axiom footprint of the
main exported theorems of `Decoupling.Entanglement.Icosahedral`.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal Matrix
open QIT
open Decoupling.LOCC

namespace Decoupling.Entanglement.Icosahedral

/-! ## Concrete icosahedral data -/

example : icoMats 0 = (⟨2, 0⟩ : IPhi) • (1 : Mat3) := by decide

example : ∀ i : Fin 60, ∀ j : Fin 60, icoMats i = icoMats j → i = j :=
  icoMats_distinct

example : ∀ i : Fin 60, ∀ k : Fin 6,
    mvI (icoMats i) (aRaw k) =
      vscaleI ((⟨2, 0⟩ : IPhi) * signI (icoAxisSign i k)) (aRaw (icoAxisPerm i k)) :=
  icoMats_axis

example : ∀ i : Fin 60, icoMats i * (icoMats i).transpose =
    (⟨2, 0⟩ : IPhi) • icoMats 0 :=
  icoMats_orth

example : icoUc 0 = 1 := icoUc_zero

example : icoMats 1 =
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩; ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩] := by decide

/-! ## Inner products and Gram matrix -/

example : ∀ i : Fin 6, innerA i i = 1 := innerA_diag
example : ∀ i : Fin 6, innerB i i = 1 := innerB_diag

example (i j : Fin 6) (hij : i ≠ j) : innerA i j * innerB i j = -1 / 5 :=
  innerA_mul_innerB i j hij

example (i j : Fin 6) (hij : i ≠ j) : innerA i j ^ 2 = 1 / 5 :=
  innerA_sq i j hij

example (i j : Fin 6) (hij : i ≠ j) : innerB i j ^ 2 = 1 / 5 :=
  innerB_sq i j hij

example : prodGram = (6 / 5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
    (1 / 5 : ℂ) • allOnes6 :=
  prodGram_eq_formula

example : prodGram * prodGram = (6 / 5 : ℂ) • prodGram := prodGram_mul_self
example : Matrix.trace prodGram = 6 := prodGram_trace
example : Matrix.rank prodGram = 5 := prodGram_rank

/-! ## Projector ranks, traces, PPT and the twirl -/

example : Matrix.rank icoQ = 5 := rank_icoQ
example : Matrix.rank icoP = 4 := rank_icoP
example : Matrix.trace icoQ = 5 := trace_icoQ
example : Matrix.trace icoP = 4 := trace_icoP
example : icoQ * icoQ = icoQ ∧ icoQᴴ = icoQ := icoQ_isProj
example : icoP * icoP = icoP ∧ icoPᴴ = icoP := icoP_isProj
example : Matrix.rank icoQ = 5 ∧ Matrix.rank icoP = 4 := ⟨rank_icoQ, rank_icoP⟩

example :
    icoQ = (5 / 6 : ℂ) • ∑ i : Fin 6,
      Matrix.kronecker (aState i).matrix (bState i).matrix :=
  icoQ_eq_paper

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPPT (sigmaState p ⟨hp0, hp1⟩) :=
  ico_isPPT_sigma p hp0 hp1

example : ({icoP, icoQ} : Set (CMatrix Bipartite)).Nonempty := by
  refine ⟨icoP, ?_⟩; simp

example : LinearMap.trace ℂ (CMatrix Bipartite) icoTwirlLin = 2 :=
  trace_icoTwirlLin

example (X : CMatrix Bipartite) :
    icoTwirlLin X =
      ((icoP * X).trace / 4) • icoP + ((icoQ * X).trace / 5) • icoQ :=
  icoTwirlLin_eq_twirl X

example : ∃ P : MultiRoundLOCC Qutrit Qutrit Qutrit Qutrit,
    P.WithinBellBudget 0 ∧
      ∀ X : CMatrix Bipartite, P.realization.map X = icoTwirlLin X :=
  icoTwirl_implemented_by_LOCC

example : icoTwirlProtocol.maxBellCost = 0 := icoTwirlProtocol_maxBellCost

/-! ## Icosahedral traces, orders, overlap and separability threshold -/

example : icoTraceWInt 0 = 9 ∧ icoTraceWInt 1 = 0 ∧ icoTraceWInt 2 = 1 ∧
    icoTraceWInt 3 = -1 := by decide

example :
    ((List.finRange 60).map icoOrder).count 1 = 1 ∧
    ((List.finRange 60).map icoOrder).count 2 = 15 ∧
    ((List.finRange 60).map icoOrder).count 3 = 20 ∧
    ((List.finRange 60).map icoOrder).count 5 = 24 :=
  icoOrder_counts

example :
    ((List.finRange 60).map icoTraceWInt).count 9 = 1 ∧
    ((List.finRange 60).map icoTraceWInt).count 1 = 15 ∧
    ((List.finRange 60).map icoTraceWInt).count 0 = 20 ∧
    ((List.finRange 60).map icoTraceWInt).count (-1) = 24 :=
  icoTraceW_counts

example (i : Fin 6) :
    (((aState i).matrix * sState.matrix).trace) *
      (((bState i).matrix * sState.matrix).trace) = (1 / 45 : ℂ) :=
  squared_overlap_1_45 i

example : QIT.IsSeparable.{0, 0, 0} (sigmaState 0 ⟨by norm_num, by norm_num⟩) :=
  sigmaZero_separable

example : QIT.IsSeparable.{0, 0, 0} (sigmaState (8 / 9) ⟨by norm_num, by norm_num⟩) :=
  sigma89_separable

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QIT.IsSeparable.{0, 0, 0} (sigmaState p ⟨hp0, hp1⟩) ↔ p ≤ 8 / 9 :=
  isSeparable_sigma_iff p hp0 hp1

example (ρ : State Bipartite) (hρ : QIT.IsSeparable.{0, 0, 0} ρ) :
    ((icoP * ρ.matrix).trace).re ≤ 8 / 9 :=
  separable_P_weight_le ρ hρ

/-! ## Axiom footprint -/

#print axioms icoQ_isProj
#print axioms icoP_isProj
#print axioms rank_icoQ
#print axioms rank_icoP
#print axioms icoQ_eq_paper
#print axioms ico_isPPT_sigma
#print axioms prodGram_mul_self
#print axioms prodGram_rank
#print axioms icoRotations_mul_closed
#print axioms icoRotations_inv_closed
#print axioms icoAxis_action_summary
#print axioms icoOrder_counts
#print axioms icoTraceW_counts
#print axioms trace_icoW_eq_int
#print axioms icoTwirlLin_eq_twirl
#print axioms trace_icoTwirlLin
#print axioms icoTwirlLin_range_eq_span
#print axioms icoTwirl_implemented_by_LOCC
#print axioms squared_overlap_1_45
#print axioms sigmaZero_separable
#print axioms sigma89_separable
#print axioms separable_P_weight_le
#print axioms isSeparable_sigma_iff

end Decoupling.Entanglement.Icosahedral

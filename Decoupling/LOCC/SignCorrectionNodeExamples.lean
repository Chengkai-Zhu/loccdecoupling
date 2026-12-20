import Decoupling.LOCC.SignCorrectionNode

/-!
Regression checks for the conversion, reset-stage and addressed-node module:
the public interface, the main theorems restated with their exact statements,
and foundational audits for the exported results.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

#check weakPair_stockAngle_schmidtMajorizedBy
#check weakPairConversion
#check weakPairConversion_maxBellCost
#check weakPairConversion_map
#check resetXKraus
#check resetXKraus_krausAdjoint_one
#check resetXInstrument
#check resetXInstrument_branch
#check resetReferenceKraus
#check resetReferenceKraus_weakPair
#check addressedResetXKraus
#check addressedResetXInstrument
#check addressedResetXInstrument_branch
#check addressedStage_branch
#check conversionNode
#check conversionNode_maxBellCost
#check conversionNode_map
#check highAngleProtocol_maxBellCost
#check highAngleNode
#check highAngleNode_maxBellCost
#check highAngleNode_map

/-- A reserved pair of angle `2^{-h}` majorizes the requested pair. -/
example {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    SchmidtMajorizedBy (weakPair ((1 / 2 : ℝ) ^ h)) (weakPair θ) :=
  weakPair_stockAngle_schmidtMajorizedBy hh hθ

/-- The conversion has zero Bell cost, restated verbatim. -/
example {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    (weakPairConversion hh θ hθ).maxBellCost = 0 :=
  weakPairConversion_maxBellCost hh θ hθ

/-- The conversion acts correctly on the matrix level, restated verbatim. -/
example {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    (weakPairConversion hh θ hθ).realization.map (weakPair ((1 / 2 : ℝ) ^ h)).state.matrix =
      (weakPair θ).state.matrix :=
  weakPairConversion_map hh θ hθ

/-- Completeness of the corrected reset instrument, restated verbatim. -/
example {a : Type} [Fintype a] [DecidableEq a] (A : CMatrix a) (hA : A.IsHermitian)
    (hA2 : A * A = 1) :
    MatrixMap.krausAdjoint (resetXKraus A) 1 = 1 :=
  resetXKraus_krausAdjoint_one A hA hA2

/-- The joint reference-level reset identity for arbitrary matrices, restated verbatim. -/
example {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b) (m n : Fin 2)
    (X : CMatrix (r × (a × b))) :
    resetReferenceKraus A B m n * Matrix.kronecker X (weakPair x).state.matrix *
        (resetReferenceKraus A B m n)ᴴ =
      Matrix.kronecker (((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign m n * x) A B)) * X *
          ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign m n * x) A B))ᴴ)
        (rankOneMatrix (fun bb : Fin 2 × Fin 2 => deadAmp bb)) :=
  resetReferenceKraus_weakPair x A B m n X

/-- The branch action of the addressed reset instrument, restated verbatim. -/
example {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ} (c : SlotCfg (m' + 1))
    (q : Fin c.k) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) (m : Fin 2)
    (X : CMatrix (a × Slot (m' + 1))) :
    (addressedResetXInstrument c q A hA hA2).branch m X =
      addressedResetXKraus c q A m * X * (addressedResetXKraus c q A m)ᴴ :=
  addressedResetXInstrument_branch c q A hA hA2 m X

/-- The central one-position computation, restated verbatim. -/
example {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) (hang : c.ang q = θ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) (mn : Fin 2 × Fin 2)
    (X : CMatrix (r × (a × b))) :
    MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.kron ((addressedResetXInstrument c q A hA hA2).branch mn.1)
          ((addressedResetXInstrument c q B hB hB2).branch mn.2))
        (inOf X (c.pure.state.matrix)) =
      (1 / 4 : ℂ) • inOf
        ((Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign mn.1 mn.2 * θ) A B)) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign mn.1 mn.2 * θ) A B))ᴴ)
        ((c.consume q).pure.state.matrix) :=
  addressedStage_branch c q θ hang A B hA hA2 hB hB2 mn X

/-- The conversion node has zero Bell cost, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) {h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) (hang : c.ang q = (1 / 2 : ℝ) ^ h) :
    (conversionNode (a := a) (b := b) c q hh θ hθ hang).maxBellCost = 0 :=
  conversionNode_maxBellCost c q hh θ hθ hang

/-- The conversion node action on arbitrary matrices, restated verbatim. -/
example {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h)
    (hang : c.ang q = (1 / 2 : ℝ) ^ h) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod
        (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization).map
        (inOf X (c.pure.state.matrix)) =
      inOf X ((c.withAngle q θ).pure.state.matrix) :=
  conversionNode_map c q hh θ hθ hang X

/-- The exported high-angle protocol has zero Bell cost, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleProtocol x A B hA hA2 hB hB2).maxBellCost = 0 :=
  highAngleProtocol_maxBellCost x A B hA hA2 hB hB2

/-- The high-angle node has zero Bell cost, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m' : ℕ} (c : SlotCfg (m' + 2)) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleNode c x A B hA hA2 hB hB2).maxBellCost = 0 :=
  highAngleNode_maxBellCost c x A B hA hA2 hB hB2

/-- The high-angle node action on arbitrary matrices, restated verbatim. -/
example {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1)
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod (highAngleNode c x A B hA hA2 hB hB2).realization).map
        (inOf X (c.pure.state.matrix)) =
      inOf ((Matrix.kronecker (1 : CMatrix r) (rotationGate x A B)) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ)
        ((c.teleport ht).pure.state.matrix) :=
  highAngleNode_map c ht x A B hA hA2 hB hB2 X

#print axioms weakPair_stockAngle_schmidtMajorizedBy
#print axioms weakPairConversion_maxBellCost
#print axioms weakPairConversion_map
#print axioms resetXKraus_krausAdjoint_one
#print axioms resetReferenceKraus_weakPair
#print axioms addressedResetXInstrument_branch
#print axioms addressedStage_branch
#print axioms conversionNode_maxBellCost
#print axioms conversionNode_map
#print axioms highAngleProtocol_maxBellCost
#print axioms highAngleNode_maxBellCost
#print axioms highAngleNode_map

end

end Decoupling.LOCC

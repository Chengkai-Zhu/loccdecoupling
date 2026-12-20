import Decoupling.Achievability.FiniteControl
import Decoupling.Representation.FiniteDecoder

open scoped ComplexOrder MatrixOrder Matrix
open Decoupling.Achievability Decoupling.Representation QIT

-- The choice of the polar maximizer does not require an additional hypothesis.
example {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n) (D : Mat r)
    (hD : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : (Real.sqrt p : ℂ) • (1 : Mat r) ≤ D) :
    Nonempty (FiniteControl r n 0 D (sphereControl_polarControl r) p) :=
  exists_finiteControl hr hn _ D _ hD htr p hp hpD

-- Reading back the occupied subspace needs only a left inverse.
example {r n s : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
    (F : FiniteControl r n s D C p) :
    let I := (1 : CMatrix (Word r s))
    (Matrix.kronecker F.TE I)ᴴ * (finiteGate s F.x * Matrix.kronecker F.TF I) =
      Wmat r n s D C := by
  intro I
  rw [F.intertwine, ← Matrix.mul_assoc]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    F.isometryE, I, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

-- Two-dimensional maximally mixed support, two sites, one retained.
-- Both sampled bases, the gate equation and the moment use a single control.
example :
    let D := (Real.sqrt (1/2) : ℂ) • (1 : Mat 2)
    let C := sphereControl_polarControl 2
    let I := (1 : CMatrix (Word 2 1))
    ∃ F : FiniteControl 2 2 1 D C (1/2),
      F.TFᴴ * F.TF = 1 ∧ F.TEᴴ * F.TE = 1 ∧
      finiteGate 1 F.x * Matrix.kronecker F.TF I =
        Matrix.kronecker F.TE I * Wmat 2 2 1 D C ∧
      ∑ l, ‖F.g.amp l‖ ^ 2 * Real.exp (phaseDistance (F.x l : Mat 2) ^ 2 / 16) ≤ 8 := by
  intro D C I
  have hp : 0 ≤ Real.sqrt (1/2) := Real.sqrt_nonneg _
  have hD : D.PosSemidef := Matrix.PosSemidef.one.smul (by exact_mod_cast hp)
  have hsq : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have ht : (D * D).trace = 1 := by
    unfold D
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, hsq]
    norm_num [Matrix.trace_smul]
  obtain ⟨F⟩ := exists_finiteControl (by decide : 0 < 2) (by decide : 1 ≤ 2)
    1 D C hD ht (1/2) (by norm_num) le_rfl
  refine ⟨F,F.isometryF,F.isometryE,F.intertwine,?_⟩
  have hm := F.moment
  norm_num at hm
  exact hm

-- Decoding agrees even for an entangled two-dimensional reference.
example {D : Mat 2} {C : PolarControl 2} {p : ℝ} (F : FiniteControl 2 (1+1) 1 D C p)
    (τ : State (Word 2 2)) (ω : State (Word 2 1 × Fin 2)) :
    ((finiteDecoder F 1 (by simp) τ).prod (Channel.idChannel (Fin 2))).map
        (finiteOutput F.x F.g ω) =
      ((occupiedChannel 1 1 D C 1 (by simp) τ).prod (Channel.idChannel (Fin 2))).map
        (omegaMat 2 1 1 D C ω) :=
  finiteDecoder_agreement F 1 (by simp) τ ω

#print axioms finiteGate
#print axioms finiteGate_unitary
#print axioms FiniteControl
#print axioms exists_finiteControl

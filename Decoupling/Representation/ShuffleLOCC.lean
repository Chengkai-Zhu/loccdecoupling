import Decoupling.LOCC.BellTransfer
import Decoupling.LOCC.GateSimulation
import Decoupling.Representation.DecoderExpansion

/-!
# Shared random shuffling at zero Bell cost

Alice samples a group element without disturbing the input and broadcasts
it. Both laboratories apply the corresponding local unitary. The implementation
works on the entire matrix space, so it also handles inputs entangled with a
reference. The sampling step works for arbitrary families of adaptive trees.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {G A B X Y R : Type} [Group G] [Fintype G]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]

private theorem id_map (M : CMatrix A) : (Channel.idChannel A).map M = M := by
  simp [Channel.idChannel, MatrixMap.ofKraus]

private def coin (G A : Type) [Group G] [Fintype G] [Fintype A] [DecidableEq A] :
    FiniteInstrument A A G where
  branch _ := (Fintype.card G : ℝ)⁻¹ • (Channel.idChannel A).map
  branchTraceNonincreasingCP _ := by
    constructor
    · exact Matrix.PosSemidef.smul (Channel.idChannel A).completelyPositive
        (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)
    · intro M hM
      rw [LinearMap.smul_apply, id_map, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      have h : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
      exact mul_le_of_le_one_left (by simpa using (Complex.le_def.mp hM.trace_nonneg).1)
        (inv_le_one_of_one_le₀ h)
  total := Channel.idChannel A
  sum_branch_eq_total := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ (by positivity : (Fintype.card G : ℝ) ≠ 0)]

/-- Uniform shared randomness for a finite family of adaptive protocols. -/
def sharedChoice (P : G → MultiRoundLOCC A B X Y) : MultiRoundLOCC A B X Y :=
  .alice (coin G A) (fun _ ↦ 0) P

theorem sharedChoice_cost (P : G → MultiRoundLOCC A B X Y) {t : ℕ}
    (h : ∀ g, (P g).maxBellCost ≤ t) : (sharedChoice P).maxBellCost ≤ t := by
  change (Finset.univ.sup fun g ↦ 0 + (P g).maxBellCost) ≤ t
  exact Finset.sup_le fun g _ ↦ by simpa using h g

theorem sharedChoice_apply (P : G → MultiRoundLOCC A B X Y) (M : CMatrix (A × B)) :
    (sharedChoice P).realization.map M =
      (Fintype.card G : ℝ)⁻¹ • ∑ g, (P g).realization.map M := by
  have he (g : G) : MatrixMap.kron ((coin G A).branch g) (Channel.idChannel B).map M =
      (Fintype.card G : ℝ)⁻¹ • M := by
    ext i j
    rw [MatrixMap.kron_idChannel_apply_slice]
    change ((Fintype.card G : ℝ)⁻¹ • (Channel.idChannel A).map
      (Matrix.of fun x y ↦ M (x,i.2) (y,j.2))) i.1 j.1 = _
    rw [id_map]
    rfl
  simp only [sharedChoice, MultiRoundLOCC.realization, instrumentChannel,
    FiniteInstrument.prodIdRight_branch, LinearMap.sum_apply, LinearMap.comp_apply, he,
    LinearMap.map_smul_of_tower, Finset.smul_sum]

private theorem product_unitary_apply (U : Matrix.unitaryGroup A ℂ)
    (V : Matrix.unitaryGroup B ℂ) (M : CMatrix (A × B)) :
    ((unitaryChannel U.1 U.2).prod (unitaryChannel V.1 V.2)).map M =
      Matrix.kronecker U.1 V.1 * M * (Matrix.kronecker U.1 V.1)ᴴ := by
  let T := unitaryChannel (Matrix.kronecker U.1 V.1) (Matrix.kronecker_mem_unitary U.2 V.2)
  have hT (N : CMatrix (A × B)) : T.map N =
      Matrix.kronecker U.1 V.1 * N * (Matrix.kronecker U.1 V.1)ᴴ := by
    simp [T, unitaryChannel, MatrixMap.ofKraus]
  have h : ((unitaryChannel U.1 U.2).prod (unitaryChannel V.1 V.2)).map = T.map := by
    apply MatrixMap.choi_inj
    ext ⟨⟨i,j⟩,x⟩ ⟨⟨i',j'⟩,y⟩
    simp only [MatrixMap.choi, single_prod_eq_kronecker_single, Channel.prod_map_kronecker,
      hT, unitaryChannel_map]
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  rw [h, hT]

variable (U : G → Matrix.unitaryGroup A ℂ) (V : G → Matrix.unitaryGroup B ℂ)

/-- Synchronized product-unitary conjugation averaged over a finite group. -/
def sharedShuffle : Channel (A × B) (A × B) :=
  (sharedChoice fun g ↦ MultiRoundLOCC.terminal
    (unitaryChannel (U g).1 (U g).2) (unitaryChannel (V g).1 (V g).2)).realization

theorem sharedShuffle_free : BellRealizable 0 (sharedShuffle U V) :=
  BellRealizable.of_tree _ (Nat.eq_zero_of_le_zero (sharedChoice_cost _ (fun _ ↦ le_rfl)))

theorem sharedShuffle_apply (M : CMatrix (A × B)) :
    (sharedShuffle U V).map M =
      (Fintype.card G : ℝ)⁻¹ • ∑ g, Matrix.kronecker (U g).1 (V g).1 * M *
        (Matrix.kronecker (U g).1 (V g).1)ᴴ := by
  rw [sharedShuffle, sharedChoice_apply]
  exact congrArg ((Fintype.card G : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ ↦
    product_unitary_apply (U g) (V g) M)

theorem sharedShuffle_reference (M : CMatrix (R × (A × B))) :
    ((Channel.idChannel R).prod (sharedShuffle U V)).map M =
      (Fintype.card G : ℝ)⁻¹ • ∑ g,
        Matrix.kronecker (1 : CMatrix R) (Matrix.kronecker (U g).1 (V g).1) * M *
          (Matrix.kronecker (1 : CMatrix R) (Matrix.kronecker (U g).1 (V g).1))ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change MatrixMap.kron (Channel.idChannel R).map (sharedShuffle U V).map M (i,x) (j,y) = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  let N : CMatrix (A × B) := Matrix.of fun u v ↦ M (i,u) (j,v)
  change (sharedShuffle U V).map N x y = _
  rw [sharedShuffle_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let P := Matrix.kronecker (U g).1 (V g).1
  change (P * N * Pᴴ) x y = (Matrix.kronecker (1 : CMatrix R) P * M *
    (Matrix.kronecker (1 : CMatrix R) P)ᴴ) (i,x) (j,y)
  simp [N, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

/-- Local decoding, physical transfer, local unpacking and the final shared
shuffle use only the Bell supply needed for the message. -/
theorem decodeTransfer_shuffle {t : ℕ} {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (decode : Channel X (BellHalf t × a)) (retain : Channel Y b)
    (finishA : Channel a A) (finishB : Channel (BellHalf t × b) B) :
    BellRealizable t ((sharedShuffle U V).comp ((finishA.prod finishB).comp
      ((Channel.reindex (moveMessage (BellHalf t) a b)).comp (decode.prod retain)))) := by
  exact (BellRealizable.decodeTransfer decode retain finishA finishB).thenChannel
    (sharedShuffle_free U V)

end

end Decoupling.Representation

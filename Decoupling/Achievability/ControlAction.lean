import Decoupling.Achievability.FiniteEmbedding
import Decoupling.Achievability.RegisterLayout
import Decoupling.Achievability.CutGenerator

/-!
# Action of the simulated generator on the physical support

Implement the scalar phases by a local channel following the simulated
rotation. The ideal action is computed before any postprocessing and for
an arbitrary reference, including inputs entangled with the retained sites.
-/

open QIT Matrix Decoupling.LOCC Decoupling.Representation
open scoped Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {X Z R a b : Type} [Fintype X] [DecidableEq X] [Fintype Z]
  [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {M r s n h : ℕ}

private theorem present_mul (E : Matrix X Z ℂ) (Y : CMatrix (Z × R)) (V : CMatrix X) :
    Matrix.kronecker (1 : CMatrix R) V * present E Y *
      (Matrix.kronecker (1 : CMatrix R) V)ᴴ = present (V * E) Y := by
  ext i j
  rw [present_apply, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.one_apply,
    Matrix.conjTranspose_apply, ite_mul, apply_ite, present_apply,
    Finset.mul_sum, Finset.sum_mul, Matrix.of_apply, mul_assoc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private theorem present_intertwine (E : Matrix X Z ℂ) (Y : CMatrix (Z × R))
    (V : CMatrix X) (W : CMatrix Z) (hv : V * E = E * W) :
    Matrix.kronecker (1 : CMatrix R) V * present E Y *
      (Matrix.kronecker (1 : CMatrix R) V)ᴴ =
      present E (Matrix.kronecker W (1 : CMatrix R) * Y * (Matrix.kronecker W (1 : CMatrix R))ᴴ) := by
  rw [present_mul, hv]
  have hm : Matrix.kronecker (E * W) (1 : CMatrix R) =
      Matrix.kronecker E (1 : CMatrix R) * Matrix.kronecker W (1 : CMatrix R) := by
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [present, hm, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem product_conj (U : CMatrix a) (V : CMatrix b)
    (hu : U ∈ Matrix.unitaryGroup a ℂ) (hv : V ∈ Matrix.unitaryGroup b ℂ) :
    ((unitaryChannel U hu).prod (unitaryChannel V hv)).map =
      (unitaryChannel (Matrix.kronecker U V) (Matrix.kronecker_mem_unitary hu hv)).map := by
  have hh (N : CMatrix (a × b)) :
      (unitaryChannel (Matrix.kronecker U V) (Matrix.kronecker_mem_unitary hu hv)).map N =
      Matrix.kronecker U V * N * (Matrix.kronecker U V)ᴴ := by
    simp [unitaryChannel, MatrixMap.ofKraus]
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,x⟩ ⟨⟨i',j'⟩,y⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single, Channel.prod_map_kronecker,
    hh, unitaryChannel_map]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

private theorem prod_id_conj (U : CMatrix a) (hu : U ∈ Matrix.unitaryGroup a ℂ)
    (N : CMatrix (R × a)) :
    ((Channel.idChannel R).prod (unitaryChannel U hu)).map N =
      Matrix.kronecker (1 : CMatrix R) U * N * (Matrix.kronecker (1 : CMatrix R) U)ᴴ := by
  have he : Channel.idChannel R = unitaryChannel 1 (one_mem _) := by
    rw [Channel.mk.injEq]
    ext M i j
    simp [Channel.idChannel, unitaryChannel, MatrixMap.ofKraus]
  rw [he, product_conj]
  exact unitaryChannel_map _ _ _

/-- Product-unitary conjugation needs no nonlocal resource. -/
theorem product_conjugation_free (U : CMatrix a) (V : CMatrix b)
    (hu : U ∈ Matrix.unitaryGroup a ℂ) (hv : V ∈ Matrix.unitaryGroup b ℂ) :
    BellRealizable 0 (unitaryChannel (Matrix.kronecker U V)
      (Matrix.kronecker_mem_unitary hu hv)) := by
  have he : (unitaryChannel U hu).prod (unitaryChannel V hv) =
      unitaryChannel (Matrix.kronecker U V) (Matrix.kronecker_mem_unitary hu hv) := by
    rw [Channel.mk.injEq]
    exact product_conj U V hu hv
  rw [← he]
  exact BellRealizable.localChannels _ _

private theorem act_present (E : Matrix X Z ℂ) (Y : CMatrix (Z × R))
    (V W : CMatrix X) (G : CMatrix Z) (hv : V ∈ Matrix.unitaryGroup X ℂ)
    (he : V * W * E = E * G) :
    let U := Matrix.kronecker (1 : CMatrix R) W
    ((Channel.idChannel R).prod (unitaryChannel V hv)).map
      (U * present E Y * Uᴴ) =
      present E (Matrix.kronecker G (1 : CMatrix R) * Y * (Matrix.kronecker G (1 : CMatrix R))ᴴ) := by
  dsimp only
  rw [prod_id_conj]
  have hk : Matrix.kronecker (1 : CMatrix R) (V * W) =
      Matrix.kronecker (1 : CMatrix R) V * Matrix.kronecker (1 : CMatrix R) W := by
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have ha := present_intertwine E Y (V * W) G he
  rw [hk, Matrix.conjTranspose_mul] at ha
  simp only [Matrix.mul_assoc] at ha ⊢
  exact ha

/-- The same local phase channel implements every reference extension. -/
theorem cut_action (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) (hn : 1 ≤ n) (hh : h ≤ n) (s : ℕ) :
    ∃ (H : Fin M → CMatrix (a × b))
      (L : Channel ((Fin M × (Fin s → a)) × (Fin s → b)) ((Fin M × (Fin s → a)) × (Fin s → b))),
      (∀ l, (H l).IsHermitian) ∧
      (∀ l, ‖H l‖ ≤ Real.pi / 2 * ((h : ℝ) / n)) ∧ BellRealizable 0 L ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (g : PureVector (Fin M)) (ω : State (Word r s × R)),
        let U := Matrix.kronecker (1 : CMatrix R)
          (NormedSpace.exp (Complex.I • controlHamiltonian s H))
        ((Channel.idChannel R).prod L).map
          (U * present (controlEmbedding E s M) (packetInput g ω) * Uᴴ) =
          present (controlEmbedding E s M) (finiteOutput (cutControl n h x) g ω) := by
  obtain ⟨z,B,hz,hB,hb,hx⟩ := cut_generators x hn hh
  let P := controlPhase a s z
  let Q := (1 : CMatrix (Fin s → b))
  let V := Matrix.kronecker P Q
  have hp := controlPhase_unitary a s z hz
  have hq : Q ∈ Matrix.unitaryGroup (Fin s → b) ℂ := one_mem _
  have hv : V ∈ Matrix.unitaryGroup _ ℂ := Matrix.kronecker_mem_unitary hp hq
  let H := fun l ↦ E * B l * Eᴴ
  let W := NormedSpace.exp (Complex.I • controlHamiltonian s H)
  refine ⟨H,unitaryChannel V hv,
    fun l ↦ embedding_hermitian E _ (hB l),
    fun l ↦ (embedding_norm_le E hE _).trans (hb l),product_conjugation_free P Q hp hq,?_⟩
  intro R _ _ g ω
  exact act_present (controlEmbedding E s M) (packetInput g ω) V W
    (finiteGate s (cutControl n h x)) hv (phase_exp_control_embedding E hE s B _ z hx)

end
end Decoupling.Achievability

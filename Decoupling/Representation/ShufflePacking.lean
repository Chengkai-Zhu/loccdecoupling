import Decoupling.Representation.ShuffleSupport
import Decoupling.Representation.ShuffleTransfer
import Decoupling.Representation.OccupiedChannel
import Decoupling.Achievability.FiniteEmbedding
import Decoupling.LOCC.ExactReplacement

/-!
# Packing the missing sites for the physical decoder

A single message alphabet carries a coherent copy of Bob's missing sites
and one orthogonal failure letter. Alice reconstructs the missing pairs
locally before transferring the message. The retained Alice sites are
reordered but undergo no further operation.
-/

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {a b L K X U : Type} {r s h M : ℕ}

/-- The flag and the data together fit in a linear Bell budget. -/
theorem exists_payload (b : Type) [Fintype b] [DecidableEq b] (hh : 1 ≤ h) :
    ∃ (m : TensorPower b h ↪ BellHalf (h * (ceilLog2 (Fintype.card b) + 1)))
      (f : BellHalf (h * (ceilLog2 (Fintype.card b) + 1))), ∀ x, f ≠ m x := by
  let d := ceilLog2 (Fintype.card b)
  have hc : Fintype.card (Option (TensorPower b h)) ≤ Fintype.card (BellHalf (h * (d+1))) := by
    unfold BellHalf
    rw [Fintype.card_option, tensorPower_card, tensorPower_card, Fintype.card_fin,
      Nat.mul_add, Nat.mul_one, pow_add]
    have h1 : (Fintype.card b)^h ≤ 2^(h*d) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 _) _
    have h2 : 2 ≤ 2^h := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hh
    have hp : 0 < 2^(h*d) := by positivity
    exact (show (Fintype.card b)^h + 1 ≤ 2^(h*d) * 2 by omega).trans
      (Nat.mul_le_mul_left _ h2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨⟨fun x ↦ e (some x), fun _ _ h ↦ Option.some.inj (e.injective h)⟩,
    e none, fun _ h ↦ by cases e.injective h⟩

/-- Retained sites followed by the tensor power of the missing sites. -/
def splitSites (a : Type) (s h : ℕ) : TensorPower a (s+h) ≃ (Fin s → a) × TensorPower a h :=
  (tensorPowerEquiv _).trans ((Fin.appendEquiv s h).symm.trans
    ((Equiv.refl _).prodCongr (tensorPowerEquiv h).symm))

private def encoding [DecidableEq U] (e : X ↪ U) : Matrix U X ℂ :=
  Matrix.of fun i j ↦ if i = e j then 1 else 0

private theorem encoding_isometry [Fintype U] [DecidableEq U] [DecidableEq X] (e : X ↪ U) :
    (encoding e)ᴴ * encoding e = 1 := by
  ext i j
  simp [encoding, Matrix.mul_apply, Matrix.one_apply, apply_ite]
  split <;> simp_all [eq_comm]

private theorem encoding_mul [Fintype X] [DecidableEq U] (e : X ↪ U)
    (D : Matrix X K ℂ) (i : X) (j : K) : (encoding e * D) (e i) j = D i j := by
  classical
  simp [encoding, Matrix.mul_apply, ite_mul]

private def bobOrder (s : ℕ) (m : TensorPower b h ↪ L) :
    TensorPower b (s+h) ↪ L × (Fin s → b) where
  toFun x := (m (splitSites b s h x).2, (splitSites b s h x).1)
  inj' _ _ hxy := (splitSites b s h).injective
    (Prod.ext (congrArg Prod.snd hxy) (m.injective (congrArg Prod.fst hxy)))

private def aliceOrder (a K : Type) (s : ℕ) (m : TensorPower b h ↪ L) :
    ((TensorPower a h × TensorPower b h) × K) × (Fin s → a) ↪
      (L × TensorPower a (s+h)) × K where
  toFun x := ((m x.1.1.2, (splitSites a s h).symm (x.2,x.1.1.1)), x.1.2)
  inj' := by
    rintro ⟨⟨⟨x,y⟩,k⟩,z⟩ ⟨⟨⟨x',y'⟩,k'⟩,z'⟩ he
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he
    exact Prod.ext (Prod.ext (Prod.ext he.1.2.2 he.1.1) he.2) he.1.2.1

variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

/-- Isometry specifying Bob's joint unpacking channel. -/
def bobPacking (s : ℕ) (m : TensorPower b h ↪ L) :
    Matrix (L × (Fin s → b)) (TensorPower b (s+h)) ℂ :=
  encoding (bobOrder s m)

theorem bobPacking_isometry (s : ℕ) (m : TensorPower b h ↪ L) :
    (bobPacking s m)ᴴ * bobPacking s m = 1 := encoding_isometry _

omit [Fintype b] [Fintype L] in
theorem bobPacking_flag (s : ℕ) (m : TensorPower b h ↪ L) (f : L) (hf : ∀ x, f ≠ m x)
    (y : Fin s → b) (z : TensorPower b (s+h)) : bobPacking s m (f,y) z = 0 := by
  exact ite_eq_right fun he ↦ hf _ (congrArg Prod.fst he)

/-- The physical operation on Alice's retained sites and the control. -/
def alicePacking (s : ℕ) (m : TensorPower b h ↪ L) (E : Matrix (a × b) (Fin r) ℂ)
    (J : Matrix (Word r h × K) (Fin M) ℂ) :
    Matrix ((L × TensorPower a (s+h)) × K) (Fin M × (Fin s → a)) ℂ :=
  encoding (aliceOrder a K s m) *
    Matrix.kronecker (Matrix.kronecker (physicalSupport h E) (1 : CMatrix K) * J)
      (1 : CMatrix (Fin s → a))

theorem alicePacking_contraction (s : ℕ) (m : TensorPower b h ↪ L)
    (E : Matrix (a × b) (Fin r) ℂ) (he : Eᴴ * E = 1)
    (J : Matrix (Word r h × K) (Fin M) ℂ) (hj : Jᴴ * J ≤ 1) :
    (alicePacking s m E J)ᴴ * alicePacking s m E J ≤ 1 := by
  unfold alicePacking Matrix.kronecker
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (encoding _)ᴴ,
    encoding_isometry, Matrix.one_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ J,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    physicalSupport_isometry h E he, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [Matrix.le_iff]
  convert! (Matrix.le_iff.mp hj).kronecker (Matrix.PosSemidef.one (n := Fin s → a)) using 1
  rw [← show Matrix.kronecker (1 : CMatrix (Fin M)) (1 : CMatrix (Fin s → a)) = 1 from
    Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

omit [Fintype L] [Fintype b] in
theorem bobPacking_data (s : ℕ) (m : TensorPower b h ↪ L) (z : TensorPower b h)
    (y : Fin s → b) (u : TensorPower b (s+h)) :
    bobPacking s m (m z,y) u = (1 : CMatrix _) ((splitSites b s h).symm (y,z)) u := by
  have he : (m z,y) = bobOrder s m ((splitSites b s h).symm (y,z)) := by
    change (m z,y) = (m (splitSites b s h ((splitSites b s h).symm (y,z))).2,
      (splitSites b s h ((splitSites b s h).symm (y,z))).1)
    rw [Equiv.apply_symm_apply]
  rw [he]
  simp [bobPacking, encoding, Matrix.one_apply]

omit [Fintype L] [DecidableEq b] in
theorem alicePacking_data (s : ℕ) (m : TensorPower b h ↪ L) (E : Matrix (a × b) (Fin r) ℂ)
    (J : Matrix (Word r h × K) (Fin M) ℂ) (x : Fin s → a) (u : TensorPower a h)
    (v : TensorPower b h) (k : K) (i : Fin M) (y : Fin s → a) :
    alicePacking s m E J ((m v,(splitSites a s h).symm (x,u)),k) (i,y) =
      (Matrix.kronecker (physicalSupport h E) (1 : CMatrix K) * J) ((u,v),k) i *
        (1 : CMatrix _) x y :=
  encoding_mul (aliceOrder a K s m) (Matrix.kronecker
    (Matrix.kronecker (physicalSupport h E) (1 : CMatrix K) * J)
    (1 : CMatrix (Fin s → a))) (((u,v),k),x) (i,y)

omit [Fintype L] [DecidableEq b] in
theorem alicePacking_flag (s : ℕ) (m : TensorPower b h ↪ L) (f : L) (hf : ∀ x, f ≠ m x)
    (E : Matrix (a × b) (Fin r) ℂ) (J : Matrix (Word r h × K) (Fin M) ℂ)
    (x : TensorPower a (s+h)) (k : K) (i : Fin M) (y : Fin s → a) :
    alicePacking s m E J ((f,x),k) (i,y) = 0 := by
  rw [alicePacking, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have he : ((f,x),k) ≠ aliceOrder a K s m w := fun he ↦ hf _ (congrArg (·.1.1) he)
  simp [encoding, he]

end

end Decoupling.Representation

import Decoupling.LOCC.ResourceComposition
import Decoupling.LOCC.ResourceMonotonicity

/-!
# Sequential composition with physical Bell inputs

The two trees may change both local register types. The first tree has
access only to its own part of the budget. The reserved halves are passed
unchanged to the second tree. The matrix identities hold on all inputs,
including slices of states with an external reference.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

/-- A channel implemented by a single adaptive tree using the specified
physical input and respecting the same cap on each path. -/
def BellRealizable (k : ℕ) (Φ : Channel (a × b) (c × d)) : Prop :=
  ∃ P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) c d,
    P.maxBellCost ≤ k ∧ ∀ M, P.realization.map ((appendBellResource k).map M) = Φ.map M

private def splitSupply (a : Type) (k t : ℕ) :
    a × BellHalf (k + t) ≃ (a × BellHalf k) × BellHalf t :=
  ((Equiv.refl a).prodCongr (TensorPower.takeDropEquiv (Fin 2) k t)).trans
    (Equiv.prodAssoc _ _ _).symm

private theorem splitSupply_map (k t : ℕ) (M : CMatrix (a × b)) :
    (Channel.reindex ((splitSupply a k t).prodCongr (splitSupply b k t))).map
      ((appendBellResource (k+t)).map M) =
      localPair ((appendBellResource k).map M) (bellResource t).matrix := by
  let e := TensorPower.takeDropEquiv (Fin 2) k t
  have he (i j : BellHalf k × BellHalf t) (i' j' : BellHalf k × BellHalf t) :
      (bellResource (k+t)).matrix (e.symm i, e.symm j) (e.symm i', e.symm j') =
        (bellResource k).matrix (i.1,j.1) (i'.1,j'.1) *
          (bellResource t).matrix (i.2,j.2) (i'.2,j'.2) := by
    have h := congrFun (congrFun (splitBellResource k t) (i,j)) (i',j')
    rw [reindex_map_apply] at h
    exact h
  ext ⟨⟨⟨i,u⟩,s⟩,⟨j,v⟩,z⟩ ⟨⟨⟨i',u'⟩,s'⟩,⟨j',v'⟩,z'⟩
  rw [reindex_map_apply, appendBellResource_apply, localPair, Matrix.of_apply,
    appendBellResource_apply]
  change M (i,j) (i',j') * (bellResource (k+t)).matrix
    (e.symm (u,s), e.symm (v,z)) (e.symm (u',s'), e.symm (v',z')) = _
  rw [he, ← mul_assoc]

namespace BellRealizable

/-- A free adaptive tree remains free in the physical zero-pair convention. -/
theorem of_tree (P : MultiRoundLOCC a b c d) (hp : P.maxBellCost = 0) :
    BellRealizable 0 P.realization := by
  let A : a × BellHalf 0 ≃ a := Equiv.prodPUnit a
  let B : b × BellHalf 0 ≃ b := Equiv.prodPUnit b
  let T : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) a b :=
    .terminal (Channel.reindex A) (Channel.reindex B)
  refine ⟨T.seq' P, (T.seq'_maxBellCost_le P).trans (by rw [hp]; exact le_rfl), ?_⟩
  intro M
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply]
  congr 1
  change ((Channel.reindex A).prod (Channel.reindex B)).map _ = _
  rw [reindex_prod_eq_prodCongr]
  ext i j
  rw [reindex_map_apply, appendBellResource_apply]
  change M i j * 1 = M i j
  rw [mul_one]

theorem localChannels (A : Channel a c) (B : Channel b d) : BellRealizable 0 (A.prod B) :=
  of_tree (.terminal A B) rfl

theorem effective (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b)
    (hp : P.maxBellCost ≤ k) : BellRealizable k (effectiveChannel k P) :=
  ⟨P, hp, fun _ ↦ rfl⟩

/-- Add the budgets, splitting the actual entanglement before the first step. -/
theorem thenChannel {Φ : Channel (a × b) (c × d)} {Ψ : Channel (c × d) (x × y)}
    (hΦ : BellRealizable k Φ) (hΨ : BellRealizable t Ψ) :
    BellRealizable (k+t) (Ψ.comp Φ) := by
  obtain ⟨P, hp, hP⟩ := hΦ
  obtain ⟨Q, hq, hQ⟩ := hΨ
  let T : MultiRoundLOCC (a × BellHalf (k+t)) (b × BellHalf (k+t))
      ((a × BellHalf k) × BellHalf t) ((b × BellHalf k) × BellHalf t) :=
    .terminal (Channel.reindex (splitSupply a k t)) (Channel.reindex (splitSupply b k t))
  let W := P.withIdle (BellHalf t) (BellHalf t)
  refine ⟨(T.seq' W).seq' Q, ?_, ?_⟩
  · have h₁ := T.seq'_maxBellCost_le W
    have h₂ := (T.seq' W).seq'_maxBellCost_le Q
    have h₃ : W.maxBellCost = P.maxBellCost := P.withIdle_maxBellCost _ _
    have h₄ : T.maxBellCost = 0 := rfl
    omega
  intro M
  have he : T.realization.map ((appendBellResource (k+t)).map M) =
      localPair ((appendBellResource k).map M) (bellResource t).matrix := by
    change ((Channel.reindex (splitSupply a k t)).prod
      (Channel.reindex (splitSupply b k t))).map _ = _
    rw [reindex_prod_eq_prodCongr, splitSupply_map]
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply,
    MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply, he]
  unfold W
  rw [MultiRoundLOCC.withIdle_localPair, hP]
  change _ = Ψ.map (Φ.map M)
  rw [← hQ]
  congr 1
  ext i j
  rw [appendBellResource_apply]
  rfl

/-- Endomorphic realizations can be padded to any larger prescribed budget. -/
theorem protocol {Φ : Channel (a × b) (a × b)} (hΦ : BellRealizable k Φ) (hkt : k ≤ t) :
    ∃ P : MultiRoundLOCC (a × BellHalf t) (b × BellHalf t) a b,
      P.maxBellCost ≤ t ∧ effectiveChannel t P = Φ := by
  induction t, hkt using Nat.le_induction with
  | base =>
    obtain ⟨P, hp, he⟩ := hΦ
    exact ⟨P, hp, by rw [Channel.mk.injEq]; exact LinearMap.ext he⟩
  | succ t _ ih =>
    obtain ⟨P, hp, he⟩ := ih
    exact ⟨enlargeProtocolSucc t P, by simpa [enlargeProtocolSucc] using hp.trans (Nat.le_succ t),
      (enlargeProtocolSucc_effectiveChannel t P).trans he⟩

end BellRealizable
end
end Decoupling.LOCC

import Decoupling.LOCC.SignCorrectionLayout
import Decoupling.LOCC.SignCorrectionPreparation
import Decoupling.LOCC.SignCorrectionNielsen
import Decoupling.LOCC.ResourceComposition
import Decoupling.LOCC.SignCorrectionLoop
import Decoupling.LOCC.SignCorrectionOverflow

/-!
# Preparing the root and executing the sign-correction loop

The tree receives only qubit Bell pairs. Local initialization, weak-stock
preparation, distribution of the untouched reserve and the adaptive loop are
all explicit LOCC operations. The same tree works for every reference.
-/

open QIT Matrix

namespace Decoupling.LOCC.WeakStock
noncomputable section

/-- Supply local blank registers to a preparation protocol. -/
theorem exists_from_bell {x : Type} [Fintype x] [DecidableEq x] {k : ℕ}
    (P : MultiRoundLOCC (x × BellHalf k) (x × BellHalf k) x x) (σ : State x) :
    ∃ Q : MultiRoundLOCC (BellHalf k) (BellHalf k) x x,
      Q.maxBellCost ≤ P.maxBellCost ∧ Q.realization.applyState (bellResource k) =
        (effectiveChannel k P).applyState (σ.prod σ) := by
  let e := Equiv.prodComm (BellHalf k) x
  let L := appendAndPack e σ
  let A : MultiRoundLOCC (BellHalf k) (BellHalf k) (x × BellHalf k) (x × BellHalf k) :=
    .terminal L L
  refine ⟨A.seq' P, (A.seq'_maxBellCost_le P).trans (by change 0 + _ ≤ _; simp), ?_⟩
  have ha : A.realization.map (bellResource k).matrix =
      (appendBellResource k).map (σ.prod σ).matrix := by
    change (L.prod L).map _ = _
    ext ⟨⟨i,u⟩,j,v⟩ ⟨⟨i',u'⟩,j',v'⟩
    rw [appendBellResource_apply]
    change (L.prod L).map (bellResource k).matrix (e (u,i), e (v,j)) (e (u',i'), e (v',j')) =
      σ.matrix i i' * σ.matrix j j' * (bellResource k).matrix (u,v) (u',v')
    unfold L
    rw [both_pack_map]
    dsimp only
    ring
  apply State.ext
  change (A.seq' P).realization.map _ = P.realization.map ((appendBellResource k).map _)
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply, ha]

variable {a b : Type}

/-- An actual zero-extra-cost tree prepares the padded root to accuracy δ/2. -/
theorem exists_root_protocol (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    ∃ (k : ℕ) (Q : MultiRoundLOCC (BellHalf k) (BellHalf k)
      (Slot (rootSize M gates)) (Slot (rootSize M gates))),
      k ≤ ⌈11000 * M⌉₊ ∧ Q.maxBellCost = 0 ∧
      traceNorm ((Q.realization.applyState (bellResource k)).matrix -
        (rootCfg M gates).pure.state.matrix) ≤ δ / 2 := by
  obtain ⟨ψ, B, _, hb, he, herr, hsize⟩ := exists_nielsen_stock gates hM hδ hlog
  obtain ⟨Q, hq, hprep⟩ := exists_with_reserve B (layoutChannel M gates)
  refine ⟨_, Q, hsize, Nat.eq_zero_of_le_zero (hq.trans hb.le), ?_⟩
  rw [hprep, he]
  exact (layout_error_le M gates ψ.state).trans herr

variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The adaptive branch of gate simulation with a uniform integer Bell cap. -/
theorem exists_loop_protocol [Nonempty a] [Nonempty b] (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, g.2.1.IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      g.2.2.IsHermitian ∧ g.2.2 * g.2.2 = 1)
    {δ M : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2) (hM : m0 ≤ M)
    (hm : M = gateAngleSum gates + Real.logb 2 (1 / δ)) :
    ∃ (k : ℕ) (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b),
      k ≤ ⌈11000 * M⌉₊ ∧ P.maxBellCost ≤ k ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel k P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ := by
  have hangle : 0 ≤ gateAngleSum gates := by
    clear hinv hm
    induction gates with
    | nil => exact le_rfl
    | cons g gs ih => exact add_nonneg (abs_nonneg _) ih
  obtain ⟨k, P, hk, hp, herr⟩ := exists_root_protocol gates hM hδ0 (by linarith)
  let st := rootState M gates
  let Q := loopTree st hinv
  refine ⟨k, (P.onResource a b).seq' Q, hk, ?_, ?_⟩
  · apply ((P.onResource a b).seq'_maxBellCost_le Q).trans
    rw [MultiRoundLOCC.onResource_cost, hp, show Q.maxBellCost = 0 from
      loopTree_maxBellCost st hinv]
    exact Nat.zero_le _
  intro r _ _ τ
  let ω := P.realization.applyState (bellResource k)
  let σ := st.cfg.pure.state
  let Φ := (Channel.idChannel r).prod Q.realization
  let U := Matrix.kronecker (1 : CMatrix r) (gateProduct gates)
  change traceNorm (((Channel.idChannel r).prod (effectiveChannel k _)).map τ.matrix -
    U * τ.matrix * Uᴴ) ≤ δ
  rw [run_prepared_resource]
  have h₁ := (run_resource_error_le Q τ ω σ).trans herr
  have h₂ := loopTree_error_le st hinv τ
  rw [show st.idealUnitary = gateProduct gates from rootState_idealUnitary M gates] at h₂
  have h₃ : traceNorm (Φ.map (inOf τ.matrix σ.matrix) - U * τ.matrix * Uᴴ) ≤ δ / 2 :=
    h₂.trans (by have ho : om st ≤ δ / 4 := overflow_root_le M gates hM hm hδ0 hδ
                 linarith)
  rw [← sub_add_sub_cancel _ (Φ.map (inOf τ.matrix σ.matrix)) (U * τ.matrix * Uᴴ)]
  exact (traceNorm_add_le _ _).trans ((add_le_add h₁ h₃).trans (by linarith))

end
end Decoupling.LOCC.WeakStock

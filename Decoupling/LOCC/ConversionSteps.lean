import Decoupling.LOCC.ConversionPhysical
import QIT.Protocols.FQSW.Core

/-! Sequential conversion with explicit register changes and physical Bell inputs. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

theorem conversion_contract (F : Channel a b) (ρ σ : State a) :
    (F.applyState ρ).traceNormDistance (F.applyState σ) ≤ ρ.traceNormDistance σ := by
  have h := F.normalizedTraceDistance_applyState_le ρ σ
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp h

theorem conversion_triangle (ρ σ τ : State a) :
    ρ.traceNormDistance τ ≤ ρ.traceNormDistance σ + σ.traceNormDistance τ := by
  change traceNorm _ ≤ traceNorm _ + traceNorm _
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (ρ.matrix - σ.matrix) (σ.matrix - τ.matrix)

theorem conversion_reindex_le (e : a ≃ b) (ρ σ : State a) :
    (ρ.reindex e).traceNormDistance (σ.reindex e) ≤ ρ.traceNormDistance σ := by
  simpa only [Channel.reindex_applyState] using conversion_contract (Channel.reindex e) ρ σ

theorem conversion_prod_le (ρ σ : State (a × b)) (τ : State (c × d)) :
    (bipartiteProd ρ τ).traceNormDistance (bipartiteProd σ τ) ≤ ρ.traceNormDistance σ :=
  (conversion_reindex_le _ _ _).trans (fqswProdRight_traceNormDistance_le ρ σ τ)

/-- A witness always contains a physical protocol, even for changing output sizes. -/
def ConversionStep (k : ℕ) (ε : ℝ) (ρ : State (a × b)) (σ : State (c × d)) : Prop :=
  ∃ F : Channel (a × b) (c × d), BellRealizable k F ∧ (F.applyState ρ).traceNormDistance σ ≤ ε

namespace ConversionStep

variable {ρ : State (a × b)} {σ : State (c × d)} {τ : State (x × y)} {ε δ : ℝ}

theorem trans (h : ConversionStep k ε ρ σ) (h' : ConversionStep t δ σ τ) :
    ConversionStep (k + t) (ε + δ) ρ τ := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hd⟩ := h'
  refine ⟨_, hf.thenChannel hg, ?_⟩
  rw [Channel.applyState_comp]
  exact (conversion_triangle _ (G.applyState σ) _).trans
    (add_le_add ((conversion_contract G _ _).trans he) hd)

theorem layout (A : a ≃ c) (B : b ≃ d) (he : ρ.reindex (A.prodCongr B) = σ) :
    ConversionStep 0 0 ρ σ := by
  refine ⟨_, BellRealizable.localChannels (Channel.reindex A) (Channel.reindex B), ?_⟩
  rw [reindex_prod_eq_prodCongr, Channel.reindex_applyState, he]
  simp

theorem before (A : a ≃ c) (B : b ≃ d) (he : ρ.reindex (A.prodCongr B) = σ)
    (h : ConversionStep k ε σ τ) : ConversionStep k ε ρ τ := by
  simpa using (layout A B he).trans h

theorem after (h : ConversionStep k ε ρ σ) (A : c ≃ x) (B : d ≃ y)
    (he : σ.reindex (A.prodCongr B) = τ) : ConversionStep k ε ρ τ := by
  simpa using h.trans (layout A B he)

theorem idle (h : ConversionStep k ε ρ σ) (ω : State (x × y)) :
    ConversionStep k ε (bipartiteProd ρ ω) (bipartiteProd σ ω) := by
  obtain ⟨F, ⟨P, _, he⟩, hd⟩ := h
  let e (u v : Type) : (u × v) × BellHalf k ≃ (u × BellHalf k) × v :=
    Equiv.prodAssoc u v _ |>.trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
      |>.trans (Equiv.prodAssoc _ _ _).symm
  let Q := (P.withIdle x y).reindex (e a x) (e b y) (Equiv.refl _) (Equiv.refl _)
  refine ⟨_, protocolEffectiveChannel_realizable Q, ?_⟩
  have hQ : (protocolEffectiveChannel k Q).applyState (bipartiteProd ρ ω) =
      bipartiteProd (F.applyState ρ) ω := by
    apply State.ext
    change Q.realization.map ((appendBellResource k).map _) = _
    unfold Q
    rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply]
    have hs : (Channel.reindex ((e a x).prodCongr (e b y))).map
        ((appendBellResource k).map (bipartiteProd ρ ω).matrix) =
        localPair ((appendBellResource k).map ρ.matrix) ω.matrix := by
      ext i j
      rw [reindex_map_apply, appendBellResource_apply, localPair, Matrix.of_apply,
        appendBellResource_apply]
      exact mul_right_comm _ _ _
    rw [hs, MultiRoundLOCC.withIdle_localPair, he]
    ext i j
    rw [reindex_map_apply]
    rfl
  rw [hQ]
  exact (conversion_prod_le _ _ _).trans hd

/-- Separate the right register from an arbitrary, possibly entangled, left register. -/
theorem separate (ω : State ((a × b) × (c × d)))
    (P : MultiRoundLOCC (c × BellHalf k) (d × BellHalf k) c d)
    (hω : ω.marginalB = σ) (hp : protocolError k P σ ≤ ε) :
    ConversionStep k ε (ω.reindex (swapFactorsEquiv a b c d)) (bipartiteProd ω.marginalA σ) := by
  let e (u v : Type) : (u × v) × BellHalf k ≃ (v × BellHalf k) × u :=
    (Equiv.prodAssoc u v _).trans (Equiv.prodComm _ _)
  let Q := (P.withIdle a b).reindex (e a c) (e b d) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  refine ⟨_, protocolEffectiveChannel_realizable Q, ?_⟩
  let R := (Channel.idChannel (a × b)).prod (protocolEffectiveChannel k P)
  have hQ : (protocolEffectiveChannel k Q).applyState (ω.reindex (swapFactorsEquiv a b c d)) =
      (R.applyState ω).reindex (swapFactorsEquiv a b c d) := by
    apply State.ext
    change Q.realization.map ((appendBellResource k).map _) = _
    unfold Q
    rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
      MultiRoundLOCC.withIdle_realization_map]
    ext ⟨⟨i,u⟩,j,v⟩ ⟨⟨i',u'⟩,j',v'⟩
    erw [reindex_map_apply, Matrix.submatrix_apply, MatrixMap.kron_idChannel_apply_slice,
      MatrixMap.kron_idChannel_apply_slice]
    change _ = MatrixMap.kron (Channel.idChannel (a × b)).map
      (protocolEffectiveChannel k P).map ω.matrix ((i,j),(u,v)) ((i',j'),(u',v'))
    rw [MatrixMap.kron_idChannel_left_apply_slice]
    change P.realization.map _ (u,v) (u',v') =
      P.realization.map ((appendBellResource k).map
        (fun s t ↦ ω.matrix ((i,j),s) ((i',j'),t))) (u,v) (u',v')
    apply congrArg (fun M ↦ P.realization.map M (u,v) (u',v'))
    ext z w
    erw [Matrix.submatrix_apply, reindex_map_apply, appendBellResource_apply,
      appendBellResource_apply]
    rfl
  rw [hQ]
  exact (conversion_reindex_le _ _ _).trans
    ((extensionError_protocolEffectiveChannel_le σ k P ω hω).trans hp)

end ConversionStep
end
end Decoupling.LOCC

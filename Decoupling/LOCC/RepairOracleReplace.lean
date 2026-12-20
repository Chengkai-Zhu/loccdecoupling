import Decoupling.LOCC.RepairOracleIndex
import Decoupling.LOCC.MixedRepairPreparation
import Decoupling.LOCC.ReliabilityRouting

/-! # Replacement at a specified address

Move a selected pair to the input of a compressed teleportation tree,
keep all remaining positions idle, and put the fresh pair back in place.
The same physical channel works for every binary string and every noise state.
-/

open QIT Matrix
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ}

private theorem replacement_budget (ρ : State (a × b)) :
    schmidtNumber ρ ≤ 2 ^ repairTeleportationCost a b := by
  let e (z : Type) : TensorPower z 1 ≃ z := (tensorPowerEquiv 1).trans (Equiv.funUnique (Fin 1) z)
  have he : (ρ.tensorPowerBipartite 1).reindex ((e a).prodCongr (e b)) = ρ := by
    apply State.ext
    ext i j
    rw [State.reindex_matrix, Matrix.submatrix_apply,
      Decoupling.Converse.tensorPowerBipartite_matrix_apply, Fin.prod_univ_one]
    rfl
  have hs := schmidtNumber_reindex_prodCongr_le (e a) (e b) (ρ.tensorPowerBipartite 1)
  rw [he] at hs
  simpa only [one_mul] using hs.trans (schmidtNumber_le_repair_budget ρ 1)

private theorem replacement_entry (ρ σ : State (a × b)) (x : Fin n → Fin 2)
    (i j : TensorPower a n × TensorPower b n) :
    (reliabilityString ρ σ n x).matrix i j =
      ∏ t, (if x t = 1 then σ else ρ).matrix
        (tensorPowerEquiv n i.1 t, tensorPowerEquiv n i.2 t)
        (tensorPowerEquiv n j.1 t, tensorPowerEquiv n j.2 t) := by
  induction n with
  | zero => rw [reliabilityString, Finset.univ_eq_empty, Finset.prod_empty]; rfl
  | succ n ih =>
    rw [reliabilityString, Fin.prod_univ_succ]
    exact congrArg ((if x 0 = 1 then σ else ρ).matrix (i.1.1,i.2.1) (j.1.1,j.2.1) * ·)
      (ih (fun t ↦ x t.succ) (i.1.2,i.2.2) (j.1.2,j.2.2))

private def slot (z : Type) (i : Fin n) :
    TensorPower z n ≃ z × TensorPower z (n-1) :=
  (repairOraclePick z i).trans (Equiv.prodComm _ _)

private theorem replacement_pick (ρ σ : State (a × b)) (i : Fin n) (x : Fin n → Fin 2) :
    (Channel.reindex ((slot a i).prodCongr (slot b i))).map (reliabilityString ρ σ n x).matrix =
      localPair (if x i = 1 then σ else ρ).matrix
        (reliabilityString ρ σ (n-1) (x ∘ repairOracleRest i)).matrix := by
  ext ⟨⟨u,z⟩,v,w⟩ ⟨⟨u',z'⟩,v',w'⟩
  rw [reindex_map_apply, replacement_entry, repairOracleRest_prod _ i, localPair,
    Matrix.of_apply, replacement_entry]
  simp only [slot, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, repairOraclePick_symm_site,
    repairOraclePick_symm_rest, Function.comp_apply]

private def slotInput (z : Type) (i : Fin n) (k : ℕ) :
    TensorPower z n × BellHalf k ≃ (z × BellHalf k) × TensorPower z (n-1) where
  toFun j := (((slot z i j.1).1, j.2), (slot z i j.1).2)
  invFun j := ((slot z i).symm (j.1.1,j.2), j.1.2)
  left_inv j := by simp
  right_inv j := by simp

private theorem replacement_load (i : Fin n) (k : ℕ)
    (M : CMatrix (TensorPower a n × TensorPower b n)) (N : CMatrix (a × b))
    (W : CMatrix (TensorPower a (n-1) × TensorPower b (n-1)))
    (h : (Channel.reindex ((slot a i).prodCongr (slot b i))).map M = localPair N W) :
    (Channel.reindex ((slotInput a i k).prodCongr (slotInput b i k))).map
      ((appendBellResource k).map M) = localPair ((appendBellResource k).map N) W := by
  ext ⟨⟨⟨u,p⟩,z⟩,⟨v,q⟩,w⟩ ⟨⟨⟨u',p'⟩,z'⟩,⟨v',q'⟩,w'⟩
  have he := congrFun (congrFun h ((u,z),v,w)) ((u',z'),v',w')
  rw [reindex_map_apply, localPair, Matrix.of_apply] at he
  rw [reindex_map_apply, appendBellResource_apply, localPair, Matrix.of_apply,
    appendBellResource_apply]
  exact (congrArg (· * (bellResource k).matrix (p,q) (p',q')) he).trans (mul_right_comm _ _ _)

/-- A fixed physical channel resets the requested location, irrespective of
the other letters or of the state carried at a marked location. -/
theorem repairOracleReplace (ρ : State (a × b)) {n : ℕ} (i : Fin n) :
    ∃ C : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (repairTeleportationCost a b) C ∧
      ∀ (σ : State (a × b)) (x : Fin n → Fin 2),
        C.map (reliabilityString ρ σ n x).matrix =
          (reliabilityString ρ σ n (Function.update x i 0)).matrix := by
  let k := repairTeleportationCost a b
  obtain ⟨P,hp,he⟩ := exists_compressedTeleportationProtocol_zeroCost k ρ (replacement_budget ρ)
  let Q := (P.withIdle (TensorPower a (n-1)) (TensorPower b (n-1))).reindex
    (slotInput a i k) (slotInput b i k) (slot a i).symm (slot b i).symm
  have hQ : Q.maxBellCost = 0 := by
    unfold Q
    rw [MultiRoundLOCC.reindex_maxBellCost, MultiRoundLOCC.withIdle_maxBellCost, hp]
  refine ⟨_, BellRealizable.effective Q (hQ.le.trans (Nat.zero_le _)), ?_⟩
  intro σ x
  have hout := replacement_pick ρ σ i (Function.update x i 0)
  have hs : Function.update x i 0 ∘ repairOracleRest i = x ∘ repairOracleRest i := by
    funext j
    exact Function.update_of_ne (repairOracleRest_ne i j) _ _
  rw [hs, Function.update_self, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] at hout
  have hρ (τ : State (a × b)) :
      P.realization.map ((appendBellResource k).map τ.matrix) = ρ.matrix := by
    change ((effectiveChannel k P).applyState τ).matrix = _
    rw [he, Channel.replacer_applyState]
  change Q.realization.map ((appendBellResource k).map _) = _
  unfold Q
  rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    replacement_load i k _ _ _ (replacement_pick ρ σ i x), MultiRoundLOCC.withIdle_localPair,
    hρ, ← hout]
  ext ⟨u,v⟩ ⟨u',v'⟩
  rw [reindex_map_apply, reindex_map_apply]
  simp

end
end Decoupling.LOCC

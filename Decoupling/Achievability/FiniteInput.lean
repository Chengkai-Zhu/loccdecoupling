import Decoupling.Achievability.FiniteInputChannels
import Decoupling.Achievability.FiniteInputSupport
import Decoupling.Achievability.FiniteEmbedding
import Decoupling.Representation.ShuffleSupport

/-!
# Preparing the supported input of the finite gate

For any extension of the IID source, the zero-cost preprocessing produces
the packet tensored with a supported extension of the retained word. Its
reference marginal is exactly the original one.
-/

open QIT Matrix Decoupling.Representation QIT.TensorPower

namespace Decoupling.Achievability
noncomputable section

variable {a b R : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype R] [DecidableEq R] {r s M : ℕ}

private theorem packet_entry (E : Matrix (a × b) (Fin r) ℂ)
    (g : PureVector (Fin M)) (ω : State (Word r s × R))
    (i j : R × ((Fin M × (Fin s → a)) × (Fin s → b))) :
    present (controlEmbedding E s M) (packetInput g ω) i j =
      g.state.matrix i.2.1.1 j.2.1.1 *
        present (physicalSupport s E) ω.matrix
          (i.1, (tensorPowerEquiv s).symm i.2.1.2, (tensorPowerEquiv s).symm i.2.2)
          (j.1, (tensorPowerEquiv s).symm j.2.1.2, (tensorPowerEquiv s).symm j.2.2) := by
  rw [present_apply, present_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.of_apply, controlEmbedding_apply, physicalSupport_apply, Equiv.apply_symm_apply,
    packetInput, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, apply_ite (star : ℂ → ℂ), star_zero,
    ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Appending the control on Alice's physical lab realizes exactly the
supported packet input, including every off-diagonal reference slice. -/
theorem attachPacket_present (E : Matrix (a × b) (Fin r) ℂ)
    (g : PureVector (Fin M)) (ω : State (Word r s × R)) :
    ((Channel.idChannel R).prod (attachPacket a b s g)).map
        (present (physicalSupport s E) ω.matrix) =
      present (controlEmbedding E s M) (packetInput g ω) := by
  ext i j
  rw [packet_entry]
  change MatrixMap.kron _ _ _ _ _ = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  erw [attachPacket_map]

private theorem id_comp_map {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (P : Channel X Y) (Q : Channel Y Z)
    (σ : State (R × X)) :
    ((Channel.idChannel R).prod (Q.comp P)).map σ.matrix =
      ((Channel.idChannel R).prod Q).map (((Channel.idChannel R).prod P).applyState σ).matrix := by
  ext i j
  change MatrixMap.kron (Channel.idChannel R).map (Q.comp P).map σ.matrix i j =
    MatrixMap.kron (Channel.idChannel R).map Q.map
      (MatrixMap.kron (Channel.idChannel R).map P.map σ.matrix) i j
  simp only [MatrixMap.kron_idChannel_left_apply_slice]
  rfl

/-- The supported extension exists for any input extension. The actual
channel `finitePre` depends only on the two lengths and the packet. -/
theorem exists_finiteInput (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (D : Mat r) (hD : E * (D * D) * Eᴴ = ρ.matrix)
    (s h : ℕ) (g : PureVector (Fin M))
    (σ : State (R × (TensorPower a (s+h) × TensorPower b (s+h))))
    (hσ : σ.marginalB = ρ.tensorPowerBipartite (s+h)) :
    ∃ ω : State (Word r s × R), ω.marginalA.matrix = tensorPowMatrixPi (D * D) s ∧
      ω.marginalB = σ.marginalA ∧ ((Channel.idChannel R).prod (finitePre a b s h g)).map
        σ.matrix = present (controlEmbedding E s M) (packetInput g ω) := by
  let τ := ((Channel.idChannel R).prod (retainSites a b s h)).applyState σ
  obtain ⟨ha,hb⟩ := retainSites_extension ρ s h σ hσ
  obtain ⟨ω, hω, hr, he⟩ := exists_input_compression τ (physicalSupport s E)
    (physicalSupport_isometry s E hE) (tensorPowMatrixPi (D * D) s)
    ((congrArg State.matrix hb).trans (physicalSupport_target s E ρ _ hD).symm)
  refine ⟨ω, hω, hr.trans ha, ?_⟩
  have hcomp : ((Channel.idChannel R).prod (finitePre a b s h g)).map σ.matrix =
      ((Channel.idChannel R).prod (attachPacket a b s g)).map τ.matrix :=
    id_comp_map (retainSites a b s h) (attachPacket a b s g) σ
  rw [hcomp, he, attachPacket_present]

end
end Decoupling.Achievability

import Decoupling.Converse.SubSeparable
import Decoupling.LOCC.AppendMatrix
import QIT.Channels.Diamond

/-!
# Transporting a site comparison through local register permutations

The physical permutation is local to each party. The reference may be
permuted independently, since it is discarded by the comparison.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT Decoupling.LOCC

namespace Decoupling.Converse

variable {a b c d r s : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

private theorem reindex_submatrix (e : a ≃ b) (Z : CMatrix a) :
    (Channel.reindex e).map Z = Z.submatrix e.symm e.symm := by
  ext i j
  exact reindex_map_apply e Z i j

private theorem trace_left_reindex (u : r ≃ s) (v : a ≃ b) (Z : CMatrix (r × a)) :
    (Channel.traceOutLeft s b).map ((Channel.reindex (u.prodCongr v)).map Z) =
      (Channel.reindex v).map ((Channel.traceOutLeft r a).map Z) := by
  rw [Channel.traceOutLeft_map, Channel.traceOutLeft_map]
  ext i j
  rw [reindex_map_apply]
  change (∑ t : s, (Channel.reindex (u.prodCongr v)).map Z (t,i) (t,j)) =
    ∑ t : r, Z (t,v.symm i) (t,v.symm j)
  exact Fintype.sum_equiv u.symm _ _ (fun t ↦ reindex_map_apply _ _ _ _)

/-- Reindex a separability-preserving local comparison into a larger register
order. The coefficient is unchanged. -/
theorem transport_site_bound (u : r ≃ s) (v : a ≃ c) (w : b ≃ d)
    (P : CMatrix (s × (c × d))) (Ψ : Channel (c × d) (c × d)) {R : ℝ}
    (hs : ∀ σ, IsSeparable σ → IsSeparable (Ψ.applyState σ))
    (h : ∀ Z : CMatrix (s × (c × d)), 0 ≤ Z →
      (Channel.traceOutLeft s (c × d)).map (P * Z * Pᴴ) ≤
        R • Ψ.map ((Channel.traceOutLeft s (c × d)).map Z)) :
    let e := u.prodCongr (v.prodCongr w)
    let p := P.submatrix e e
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      ∀ Z : CMatrix (r × (a × b)), 0 ≤ Z →
        (Channel.traceOutLeft r (a × b)).map (p * Z * pᴴ) ≤
          R • Ω.map ((Channel.traceOutLeft r (a × b)).map Z) := by
  let f := v.prodCongr w
  let e := u.prodCongr f
  let p := P.submatrix e e
  let L := Channel.reindex f.symm
  refine ⟨L.comp (Ψ.comp (Channel.reindex f)), ?_, ?_⟩
  · intro σ hσ
    unfold L
    rw [Channel.applyState_comp, Channel.applyState_comp, Channel.reindex_applyState,
      Channel.reindex_applyState]
    exact isSeparable_reindex_prodCongr' (hs _ (isSeparable_reindex_prodCongr' hσ v w))
      v.symm w.symm
  intro Z hz
  have hh := h _ ((Channel.reindex e).mapsPositive Z
    (Matrix.nonneg_iff_posSemidef.mp hz)).nonneg
  have hp : (Channel.reindex e).map (p * Z * pᴴ) =
      P * (Channel.reindex e).map Z * Pᴴ := by
    rw [reindex_submatrix, reindex_submatrix,
      ← Matrix.submatrix_mul_equiv _ _ _ e.symm,
      ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
    have h1 : p.submatrix e.symm e.symm = P := by
      ext i j
      simp only [p, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [h1, show pᴴ.submatrix e.symm e.symm = (p.submatrix e.symm e.symm)ᴴ from rfl, h1]
  rw [← hp, show e = u.prodCongr f from rfl, trace_left_reindex, trace_left_reindex] at hh
  have hh' := (L.mapsPositive _ (Matrix.le_iff.mp hh)).nonneg
  rw [map_sub, LinearMap.map_smul_of_tower, sub_nonneg] at hh'
  have hl (T : CMatrix (a × b)) : L.map ((Channel.reindex f).map T) = T := by
    ext i j
    simp only [L, reindex_map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [hl] at hh'
  exact hh'

end Decoupling.Converse

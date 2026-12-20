import Decoupling.Converse.LocalizationProduct
import Decoupling.Converse.LocalizationSite
import Decoupling.Converse.LocalizationTransport

/-! # A comparison channel for one site of the IID purification -/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Converse

/-- Testing a single purified site is dominated, after the reference is
discarded, by resetting that pair locally. Only the single-pair dimension
enters the bound. -/
theorem exists_iid_site {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (ρ : State (a × b)) (i : Fin (m+1)) :
    let Y := LocalizationPair a b (m+1)
    let p := localizationProj ρ i
    let Φ := Channel.traceOutLeft Y Y
    ∃ Ψ : Channel Y Y, (∀ σ, IsSeparable σ → IsSeparable (Ψ.applyState σ)) ∧
      ∀ Z, 0 ≤ Z → Φ.map (p * Z * pᴴ) ≤ (dimAB a b : ℝ)^2 • Ψ.map (Φ.map Z) := by
  have : Nonempty a := ρ.nonempty.map Prod.fst
  have : Nonempty b := ρ.nonempty.map Prod.snd
  let u := localizationPairSplit a b i
  let v := localizationSplit a i
  let w := localizationSplit b i
  let P := ρ.canonicalPurification.state.matrix
  let p := LocalizationSite.siteProjection (LocalizationPair a b m)
    (TensorPower a m) (TensorPower b m) P
  let e := u.prodCongr (v.prodCongr w)
  have he : localizationProj ρ i = p.submatrix e e := by
    rw [localizationProj_eq_site]
    rfl
  dsimp only
  rw [he]
  exact transport_site_bound u v w p
    (LocalizationSite.replace a b (TensorPower a m) (TensorPower b m))
    (fun _ h ↦ LocalizationSite.replace_separable h)
    (fun Z hZ ↦ LocalizationSite.site_bound (LocalizationPair a b m)
      (TensorPower a m) (TensorPower b m) P ρ.canonicalPurification.state.pos.nonneg
      (state_le_one _) ρ.canonicalPurification.state_matrix_mul_self Z hZ)

end Decoupling.Converse

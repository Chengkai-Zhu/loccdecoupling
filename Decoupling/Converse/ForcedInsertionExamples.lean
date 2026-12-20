import Decoupling.Converse.ForcedInsertion
open scoped BigOperators ComplexOrder MatrixOrder Matrix NNReal Kronecker
open QIT
open Decoupling.Converse
open Decoupling.LOCC
open Decoupling.LOCC.MultiRoundLOCC

noncomputable section

universe u v w x y z

example {ι : Type w} [Fintype ι] {α : Type u} [Fintype α]
    [DecidableEq α] (q : ι → ℝ) (hq : IsProbability q) (σ : ι → State α) :
    (probAverage q hq σ).matrix = ∑ i, q i • (σ i).matrix
  := by exact Decoupling.Converse.probAverage_matrix q hq σ

example {ι : Type w} [Fintype ι] {α : Type u} [Fintype α]
    [DecidableEq α] (q : ι → ℝ) (hq : IsProbability q) (σ : State α) :
    probAverage q hq (fun _ => σ) = σ
  := by exact Decoupling.Converse.probAverage_const q hq σ

example {α : Type u} [Fintype α] [DecidableEq α] :
    (n : ℕ) → (states : Fin n → State α) → (x y : TensorPower α n) →
      (productState states).matrix x y =
        ∏ i : Fin n, (states i).matrix (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)
  := by exact Decoupling.Converse.productState_matrix_apply

example {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ)
    (x : Prod (TensorPower a n) (TensorPower b n)) (t : Fin n) :
    tensorPowerEquiv (a := Prod a b) n ((tensorPowerProdEquiv a b n).symm x) t =
      (tensorPowerEquiv (a := a) n x.1 t, tensorPowerEquiv (a := b) n x.2 t)
  := by exact Decoupling.Converse.tensorPowerEquiv_prodEquiv_symm n x t

example {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ)
    (x y : Prod (TensorPower a n) (TensorPower b n)) :
    (ρ.tensorPowerBipartite n).matrix x y =
      ∏ t : Fin n, ρ.matrix
        (tensorPowerEquiv (a := a) n x.1 t, tensorPowerEquiv (a := b) n x.2 t)
        (tensorPowerEquiv (a := a) n y.1 t, tensorPowerEquiv (a := b) n y.2 t)
  := by exact Decoupling.Converse.tensorPowerBipartite_matrix_apply ρ n x y

example {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (π : Equiv.Perm (Fin n))
    (z : TensorPower (Prod a b) n) :
    tensorPowerProdEquiv a b n (permEquiv (a := Prod a b) n π z) =
      (permEquiv (a := a) n π (tensorPowerProdEquiv a b n z).1,
        permEquiv (a := b) n π (tensorPowerProdEquiv a b n z).2)
  := by exact Decoupling.Converse.tensorPowerProdEquiv_permEquiv n π z

example {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (z : TensorPower α (m + k)) (j : Fin m) :
    tensorPowerEquiv (a := α) m ((TensorPower.takeDropEquiv α m k z).1) j =
      tensorPowerEquiv (a := α) (m + k) z (Fin.castAdd k j)
  := by exact Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst m k z j

example {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (z : TensorPower α (m + k)) (l : Fin k) :
    tensorPowerEquiv (a := α) k ((TensorPower.takeDropEquiv α m k z).2) l =
      tensorPowerEquiv (a := α) (m + k) z (Fin.natAdd m l)
  := by exact Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd m k z l

example {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x : TensorPower α m) (y : TensorPower α k) (j : Fin m) :
    tensorPowerEquiv (a := α) (m + k)
        (TensorPower.appendEquiv α m k (x, y)) (Fin.castAdd k j) =
      tensorPowerEquiv (a := α) m x j
  := by exact Decoupling.Converse.tensorPowerEquiv_appendEquiv_castAdd m k x y j

example {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x : TensorPower α m) (y : TensorPower α k) (l : Fin k) :
    tensorPowerEquiv (a := α) (m + k)
        (TensorPower.appendEquiv α m k (x, y)) (Fin.natAdd m l) =
      tensorPowerEquiv (a := α) k y l
  := by exact Decoupling.Converse.tensorPowerEquiv_appendEquiv_natAdd m k x y l

example {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x x' : TensorPower α m) (y y' : TensorPower α k)
    (hx : tensorPowerEquiv (a := α) m x = tensorPowerEquiv (a := α) m x')
    (hy : tensorPowerEquiv (a := α) k y = tensorPowerEquiv (a := α) k y') :
    TensorPower.appendEquiv α m k (x, y) = TensorPower.appendEquiv α m k (x', y')
  := by exact Decoupling.Converse.tensorPower_appendEquiv_ext m k x x' y y' hx hy

example {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (m k : ℕ)
    (u : TensorPower (Prod a b) m) (v : TensorPower (Prod a b) k) :
    tensorPowerProdEquiv a b (m + k) (TensorPower.appendEquiv (Prod a b) m k (u, v)) =
      (TensorPower.appendEquiv a m k
          ((tensorPowerProdEquiv a b m u).1, (tensorPowerProdEquiv a b k v).1),
        TensorPower.appendEquiv b m k
          ((tensorPowerProdEquiv a b m u).2, (tensorPowerProdEquiv a b k v).2))
  := by exact Decoupling.Converse.tensorPowerProdEquiv_appendEquiv m k u v

example {α : Type u} [Fintype α] [DecidableEq α] (ρ : State α) :
    (∑ i : α, ρ.pos.isHermitian.eigenvalues i) = 1
  := by exact Decoupling.Converse.stateEigenvalues_sum ρ

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) : ∃ w : ℝ, BelowPositiveSpectrum ρ w ∧ w < 1
  := by exact Decoupling.Converse.exists_below_positive_spectrum ρ

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hsupp : InSupport ρ ψ) :
    (ρ.matrix - w • ψ.state.matrix).PosSemidef
  := by exact Decoupling.Converse.state_decomposition_posSemidef ρ ψ w hw hsupp

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ) :
    (ρ.matrix - w • ψ.state.matrix).trace = ((1 - w : ℝ) : ℂ)
  := by exact Decoupling.Converse.state_decomposition_trace ρ ψ w

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hw1 : w < 1) (hsupp : InSupport ρ ψ) :
    ρ.matrix = w • ψ.state.matrix + (1 - w) •
      (stateDecompositionOmega ρ ψ w hw hw1 hsupp).matrix
  := by exact Decoupling.Converse.state_decomposition_eq ρ ψ w hw hw1 hsupp

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hw1 : w < 1) (hsupp : InSupport ρ ψ) :
    ∃ ω : State α, ρ.matrix = w • ψ.state.matrix + (1 - w) • ω.matrix
  := by exact Decoupling.Converse.exists_state_decomposition ρ ψ w hw hw1 hsupp

example {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (hsupp : InSupport ρ ψ) :
    ∃ (w : ℝ) (ω : State α), 0 < w ∧ w < 1 ∧ BelowPositiveSpectrum ρ w ∧
      ρ.matrix = w • ψ.state.matrix + (1 - w) • ω.matrix
  := by exact Decoupling.Converse.exists_state_decomposition_of_support ρ ψ hsupp

example {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (b : Bool) :
    0 ≤ bitProb w b
  := by exact Decoupling.Converse.bitProb_nonneg hw0 hw1 b

example {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ)
    (z : Fin n → Bool) : 0 ≤ bernoulliBitWeight w n z
  := by exact Decoupling.Converse.bitWeight_nonneg hw0 hw1 n z

example (w : ℝ) : (∑ b : Bool, bitProb w b) = 1
  := by exact Decoupling.Converse.sum_bitProb w

example {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z) = 1
  := by exact Decoupling.Converse.sum_bitWeight_eq_one hw0 hw1 n

variable {α : Type u} [Fintype α] [DecidableEq α]

example (χ ω : State α) {n : ℕ} (z : Fin n → Bool)
    (x y : TensorPower α n) :
    (bitProductState χ ω z).matrix x y =
      ∏ i : Fin n, (bitState χ ω (z i)).matrix
        (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i)
  := by exact Decoupling.Converse.bitProductState_matrix_apply χ ω z x y

example (χ ω : State α) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (n : ℕ) (z : Fin n → Bool) :
    ((bernoulliEnsemble χ ω w hw0 hw1 n).probs z : ℝ) = bernoulliBitWeight w n z
  := by exact Decoupling.Converse.bernoulliEnsemble_probs_coe χ ω w hw0 hw1 n z

example
    (χ ω ρ : State α) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix) (n : ℕ) :
    (bernoulliEnsemble χ ω w hw0 hw1 n).averageState = ρ.tensorPower n
  := by exact Decoupling.Converse.bernoulliEnsemble_averageState_eq_tensorPower χ ω ρ w hw0 hw1 hdecomp n

example (χ ρ : State α) {n : ℕ} (S : Finset (Fin n))
    (x y : TensorPower α n) :
    (chiOnState χ ρ S).matrix x y =
      ∏ i : Fin n, (if i ∈ S then χ.matrix else ρ.matrix)
        (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i)
  := by exact Decoupling.Converse.chiOnState_matrix_apply χ ρ S x y

example {ι : Type w} [Fintype ι] [Nonempty ι] :
    IsProbability (uniformWeight (ι := ι))
  := by exact Decoupling.Converse.isProbability_uniformWeight

example {n k : ℕ} (hk : k ≤ n) :
    IsProbability (uniformSubsetWeight n k)
  := by exact Decoupling.Converse.isProbability_uniformSubsetWeight hk

example (m k : ℕ) : (appendBlock m k).card = k
  := by exact Decoupling.Converse.appendBlock_card m k

example {m k : ℕ} (l : Fin k) :
    Fin.natAdd m l ∈ appendBlock m k
  := by exact Decoupling.Converse.mem_appendBlock_natAdd l

example {m k : ℕ} (j : Fin m) :
    Fin.castAdd k j ∉ appendBlock m k
  := by exact Decoupling.Converse.not_mem_appendBlock_castAdd j

example {n : ℕ} (π : Equiv.Perm (Fin n)) (B : Finset (Fin n))
    (i : Fin n) : π i ∈ B.image π ↔ i ∈ B
  := by exact Decoupling.Converse.mem_image_perm_iff π B i

example (χ ρ : State α) (m k : ℕ)
    (π : Equiv.Perm (Fin (m + k))) :
    (appendStateWithChi χ ρ m k).reindex (permEquiv (a := α) (m + k) π) =
      chiOnState χ ρ ((appendBlock m k).image π)
  := by exact Decoupling.Converse.appendStateWithChi_reindex_permEquiv χ ρ m k π

example (χ ρ : State α) (m k : ℕ) :
    subsetAverageState χ ρ m k = permutationAverageState χ ρ m k
  := by exact Decoupling.Converse.subsetAverageState_eq_permutationAverageState χ ρ m k

example {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {n : ℕ}
    (S : Finset (Fin n)) : IsProbability (condWeight w S)
  := by exact Decoupling.Converse.condWeight_isProbability hw0 hw1 S

example {n : ℕ} (z : Fin n → Bool) (S : Finset (Fin n)) :
    0 ≤ forcedIndicator z S
  := by exact Decoupling.Converse.forcedIndicator_nonneg z S

example {n : ℕ} (w : ℝ) (hw : w ≠ 0)
    (z : Fin n → Bool) (S : Finset (Fin n)) :
    condWeight w S z = forcedIndicator z S * (w⁻¹) ^ S.card * bernoulliBitWeight w n z
  := by exact Decoupling.Converse.condWeight_eq_indicator_mul w hw z S

example (χ ω ρ : State α) (w : ℝ) (hw0 : 0 < w)
    (hw1 : w < 1) (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix)
    {n : ℕ} (S : Finset (Fin n)) :
    chiOnState χ ρ S =
      probAverage (condWeight w S) (condWeight_isProbability hw0.le hw1.le S)
        (fun z => bitProductState χ ω z)
  := by exact Decoupling.Converse.chiOnState_eq_conditionalMixture χ ω ρ w hw0 hw1 hdecomp S

example {w : ℝ} (hw0 : 0 ≤ w) (n k : ℕ) (z : Fin n → Bool) :
    0 ≤ forcedWeight w n k z
  := by exact Decoupling.Converse.forcedWeight_nonneg hw0 n k z

example (w : ℝ) {n : ℕ} (S : Finset (Fin n)) :
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S) = w ^ S.card
  := by exact Decoupling.Converse.sum_bitWeight_mul_indicator w S

example {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) :
    (∑ z : Fin n → Bool, bitMixtureWeight w n k z) = 1
  := by exact Decoupling.Converse.sum_bitWeight_mul_forcedWeight_eq_one hw0 hw1 hk

example {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) : IsProbability (bitMixtureWeight w n k)
  := by exact Decoupling.Converse.bitMixtureWeight_isProbability hw0 hw1 hk

example {w : ℝ} (hw0 : 0 < w) {n k : ℕ} (hk : k ≤ n)
    (z : Fin n → Bool) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Nat.choose n k : ℝ)⁻¹ * condWeight w S z) = bitMixtureWeight w n k z
  := by exact Decoupling.Converse.sum_condWeight_eq_bitMixtureWeight hw0 hk z

example (χ ω ρ : State α) (w : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1)
    (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix) (m k : ℕ) :
    subsetAverageState χ ρ m k =
      forcedMixtureState χ ω w hw0 hw1 (m + k) k (by omega)
  := by exact Decoupling.Converse.subsetAverageState_eq_forcedMixtureState χ ω ρ w hw0 hw1 hdecomp m k

example (w : ℝ) (n k : ℕ) :
    forcedSecondMoment w n k =
      uniformPairAverage n k (fun S T => (w⁻¹) ^ (2 * k) * w ^ (S ∪ T).card)
  := by exact Decoupling.Converse.forcedSecondMoment_eq_union w n k

example {w : ℝ} (hw : w ≠ 0) (n k : ℕ) :
    forcedSecondMoment w n k =
      uniformPairAverage n k (fun S T => (w⁻¹) ^ (S ∩ T).card)
  := by exact Decoupling.Converse.forcedSecondMoment_eq_inter hw n k

example {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    forcedSecondMoment w n k ≤
      (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k
  := by exact Decoupling.Converse.forcedSecondMoment_le_pow hw0 hw1 hk hn

example {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))
  := by exact Decoupling.Converse.forced_pow_le_exp hw0 hw1 hk hn

example {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    forcedSecondMoment w n k ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))
  := by exact Decoupling.Converse.forcedSecondMoment_le_exp hw0 hw1 hk hn

example {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (seq P Q).realization.map = Q.realization.map.comp P.realization.map
  := by exact Decoupling.LOCC.MultiRoundLOCC.seq_realization_map P Q

example {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f)
    (σ : State (Prod a b)) :
    (seq P Q).realization.applyState σ =
      Q.realization.applyState (P.realization.applyState σ)
  := by exact Decoupling.LOCC.MultiRoundLOCC.seq_realization_applyState P Q σ

example {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (seq P Q).maxBellCost ≤ P.maxBellCost + Q.maxBellCost
  := by exact Decoupling.LOCC.MultiRoundLOCC.seq_maxBellCost_le P Q

example {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f)
    {bp bq : ℕ} (hP : P.WithinBellBudget bp) (hQ : Q.WithinBellBudget bq) :
    (seq P Q).WithinBellBudget (bp + bq)
  := by exact Decoupling.LOCC.MultiRoundLOCC.seq_withinBellBudget P Q hP hQ

example {X : Type u} [Fintype X] [DecidableEq X]
    (ψ : PureVector X) (m k : ℕ) (π : Equiv.Perm (Fin (m + k)))
    (Y : CMatrix (TensorPower X m)) :
    (appendPermuteChannel ψ m k π).map Y =
      (Matrix.kronecker Y (ψ.state.tensorPower k).matrix).submatrix
        (appendPermuteEquiv X m k π).symm (appendPermuteEquiv X m k π).symm
  := by exact Decoupling.Converse.appendPermuteChannel_map ψ m k π Y

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ) :
    (insertionShuffleProtocol ψA ψB m k).maxBellCost = 0
  := by exact Decoupling.Converse.insertionShuffleProtocol_maxBellCost ψA ψB m k

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ)
    (Y : CMatrix (Prod (TensorPower a m) (TensorPower b m))) :
    (insertionShuffleProtocol ψA ψB m k).realization.map Y =
      ∑ π : Equiv.Perm (Fin (m + k)),
        ((uniformPermScalar (m + k) : ℂ) •
          ((appendPermuteChannel ψA m k π).prod
            (appendPermuteChannel ψB m k π)).map) Y
  := by exact Decoupling.Converse.insertionShuffleProtocol_realization_map ψA ψB m k Y

example
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ) (ρ : State (Prod a b)) :
    (insertionShuffleProtocol ψA ψB m k).realization.applyState
        (ρ.tensorPowerBipartite m) =
      (subsetAverageState (ψA.state.prod ψB.state) ρ m k).reindex
        (tensorPowerProdEquiv a b (m + k))
  := by exact Decoupling.Converse.insertionShuffleProtocol_realization_applyState_beta ψA ψB m k ρ

end

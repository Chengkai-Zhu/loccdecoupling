import Decoupling.Converse.InstrumentOps
import Decoupling.Converse.SeparatingScore
import Decoupling.Converse.LocalTest
import Decoupling.Converse.SequentialTest

/-!
# Wire calculus, instrument, tree and sequential bridge of the local test (issue #21 remainder)

This module contains the concrete construction of the local test of Lemma
`sm:lem:gain`: the wire calculus in the function model
`FunPair a b n = (Fin n → a) × (Fin n → b)` (`wireProd`, `embedFirst`,
`testedWires`, `recordOp`, `prefixOp`, `wireKraus`), the instrument
`wireInstrument` that measures the `k` tested wires with a Kraus family and
discards them, the instrument `testFun` of the sequential local test, and the
two-node adaptive LOCC tree `localTestProtocolFun` that realizes it.  The tree
is tied to the instrument branch by branch: `testFun_branch_eq_localTestBranchFun`
identifies the branch of `testFun` with the classical path of the tree and
`localTestProtocolFun_realization_eq_sum_branchFun` sums those paths to the
realization of the tree.

The paper's "measure the pairs in sequence" is the same instrument: the
single-pair instruments act on distinct wires and commute, so measuring the
pairs one after another or all at once gives the same branch maps.  The
equivalence with the `2k`-node protocol that literally measures pair `i` at
depth `i` is not proved here.

The bridge to the sequential local test (`SequentialTest`) is included as well:
`testFun_branch_eq_ofKraus` and `mass_eq_trace_prefix` express the branches in
Kraus form, `branch_subSeparable` is Piani's conditional separability of the
branches, `condMean_eq_marginal_law`, `score_eq_sum`,
`condMean_le_of_separable`, `branch_product` and `condMean_eq_of_product`
supply the conditional-mean hypotheses on the product input, and
`localTestOfScore` assembles them into the concrete `LocalTest` of the
separating score.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

/-- The function model of `n` pairs of `A : B`: wire `j` of the register of
Alice is `x j` and wire `j` of the register of Bob is `y j`. -/
abbrev FunPair (a b : Type) (n : ℕ) := Prod (Fin n → a) (Fin n → b)

/-- The operator acting by `F j` on the wires of `S` and by the identity elsewhere. -/
def wireProd {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n))
    (F : Fin n → CMatrix a) : CMatrix (Fin n → a) :=
  fun x y => (∏ j ∈ S, F j (x j) (y j)) * (∏ j ∈ Sᶜ, if x j = y j then (1 : ℂ) else 0)

def embedFirst {k m : ℕ} {a : Type} [DecidableEq a] (q : Fin k → a) :
    Matrix (Fin m → a) (Fin (k + m) → a) ℂ :=
  fun x y => if y = Fin.append q x then 1 else 0

def testedWires (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j.val < k)

/-- Kraus operator of the record `u` on Alice's wires. -/
def recordOp {a : Type} [Fintype a] [DecidableEq a] {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (u : Fin k → Fin cardA) : CMatrix (Fin (k + m) → a) :=
  wireProd (testedWires k (k + m)) (fun j => if h : j.val < k then KA (u ⟨j.val, h⟩) else 1)

def prefixOp {a : Type} [Fintype a] [DecidableEq a] {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    {i : ℕ} (v : Fin i → Fin cardA) : CMatrix (Fin (k + m) → a) :=
  wireProd (testedWires i (k + m)) (fun j => if h : j.val < i then KA (v ⟨j.val, h⟩) else 1)

def wireKraus {a : Type} [Fintype a] [DecidableEq a] {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (u : Fin k → Fin cardA) (q : Fin k → a) : Matrix (Fin m → a) (Fin (k + m) → a) ℂ :=
  embedFirst q * recordOp KA u

/-! ### Structural lemmas of the wire calculus -/

/-- `wireProd` only depends on the values of `F` on the wires of `S`. -/
theorem wireProd_congr {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] {S : Finset (Fin n)}
    {F G : Fin n → CMatrix a} (h : ∀ j ∈ S, F j = G j) : wireProd S F = wireProd S G := by
  ext x y
  simp only [wireProd]
  congr 1
  exact Finset.prod_congr rfl fun j hj => congrArg (fun M : CMatrix a => M (x j) (y j)) (h j hj)

/-- `wireProd` as one product over all the wires. -/
theorem wireProd_apply {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n))
    (F : Fin n → CMatrix a) (x y : Fin n → a) :
    wireProd S F x y =
      ∏ j : Fin n, (if j ∈ S then F j (x j) (y j) else if x j = y j then (1 : ℂ) else 0) := by
  symm
  simp only [wireProd]
  rw [Finset.prod_ite]
  have hS : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
  have hSc : Finset.univ.filter (fun j : Fin n => j ∉ S) = Sᶜ := by ext j; simp
  rw [hS, hSc]

private lemma sum_ite_eq_mul_ite {α : Type} [Fintype α] [DecidableEq α] (x y : α) :
    (∑ w : α, (if x = w then (1 : ℂ) else 0) * (if w = y then 1 else 0)) =
      if x = y then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq']

private lemma prod_ite_eq {α β : Type} [Fintype α] [DecidableEq β] (x y : α → β) :
    (∏ j : α, if x j = y j then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp (fun hall => h (funext hall))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), ite_eq_right h]

/-- Two wire operators multiply wire by wire. -/
theorem wireProd_mul {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n))
    (F G : Fin n → CMatrix a) :
    wireProd S F * wireProd S G = wireProd S (fun j => F j * G j) := by
  ext x y
  simp only [Matrix.mul_apply, wireProd_apply, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (κ := fun _ : Fin n => a) (fun j (w : a) =>
    (if j ∈ S then F j (x j) w else if x j = w then (1 : ℂ) else 0) *
      (if j ∈ S then G j w (y j) else if w = y j then 1 else 0))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    exact sum_ite_eq_mul_ite (x j) (y j)

/-- The conjugate transpose of a wire operator is the wire operator of the
conjugate transposes. -/
theorem wireProd_conjTranspose {n : ℕ} {a : Type} [Fintype a] [DecidableEq a]
    (S : Finset (Fin n)) (F : Fin n → CMatrix a) :
    (wireProd S F)ᴴ = wireProd S (fun j => (F j)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, wireProd_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj]
  · by_cases hxy : x j = y j
    · simp [hj, hxy]
    · have hyx : y j ≠ x j := fun h => hxy h.symm
      simp [hj, hxy, hyx]

/-- The wire operator of the identity matrices is the identity. -/
theorem wireProd_one {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n)) :
    wireProd S (fun _ : Fin n => (1 : CMatrix a)) = 1 := by
  ext x y
  simp only [wireProd_apply, Matrix.one_apply, ite_self]
  exact prod_ite_eq x y

/-! ### `embedFirst` as an isometry, and completeness of the isometries -/

/-- The first `k` wires of a wire configuration of `k + m` wires. -/
def preWires {k m : ℕ} {a : Type} (y : Fin (k + m) → a) : Fin k → a :=
  fun i => y (Fin.castLE (Nat.le_add_right k m) i)

/-- The last `m` wires of a wire configuration of `k + m` wires. -/
def sufWires {k m : ℕ} {a : Type} (y : Fin (k + m) → a) : Fin m → a :=
  fun j => y (Fin.natAdd k j)

private lemma append_preWires_sufWires {k m : ℕ} {a : Type} (y : Fin (k + m) → a) :
    Fin.append (preWires y) (sufWires y) = y := by
  ext i
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
  · show Fin.append (preWires y) (sufWires y) (Fin.castAdd m i') = y (Fin.castAdd m i')
    rw [Fin.append_left]
    rfl
  · show Fin.append (preWires y) (sufWires y) (Fin.natAdd k j') = y (Fin.natAdd k j')
    rw [Fin.append_right]
    rfl

private lemma star_ite_one (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

private lemma sum_ite_mul_ite {α : Type} [Fintype α] [DecidableEq α] (c c' : α) :
    (∑ y : α, (if y = c then (1 : ℂ) else 0) * (if y = c' then 1 else 0)) =
      if c = c' then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq']
  by_cases h : c = c'
  · simp [h]
  · simp [h, Ne.symm h]

private lemma ite_mul_ite_eq {α : Type} [DecidableEq α] (c c' z : α) :
    (if c = z then (1 : ℂ) else 0) * (if c' = z then 1 else 0) =
      (if c = c' then 1 else 0) * (if c = z then 1 else 0) := by
  by_cases hz : c = z <;> by_cases hc : c = c'
  · subst hz
    subst hc
    simp
  · subst hz
    simp [hc, Ne.symm hc]
  · simp [hc]
  · simp [hz, hc]

/-- `embedFirst q` is an isometry: it embeds the `m` remaining wires into the
`k + m` wires by fixing the first `k` wires to `q`. -/
theorem embedFirst_isometry {k m : ℕ} {a : Type} [Fintype a] [DecidableEq a] (q : Fin k → a) :
    (embedFirst (m := m) q * (embedFirst (m := m) q)ᴴ : CMatrix (Fin m → a)) = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedFirst, Matrix.one_apply,
    star_ite_one]
  rw [sum_ite_mul_ite (Fin.append q x) (Fin.append q x')]
  have hinj : Fin.append q x = Fin.append q x' ↔ x = x' := by
    constructor
    · intro h
      funext j
      have hj := congrFun h (Fin.natAdd k j)
      simpa only [Fin.append_right] using hj
    · rintro rfl
      rfl
  simp only [hinj]

private lemma sum_ite_append_eq {k m : ℕ} {a : Type} [Fintype a] [DecidableEq a]
    (y : Fin (k + m) → a) (q : Fin k → a) :
    (∑ x : Fin m → a, if y = Fin.append q x then (1 : ℂ) else 0) =
      if q = preWires y then 1 else 0 := by
  by_cases hq : q = preWires y
  · subst hq
    rw [ite_eq_left rfl]
    have h : (∑ x : Fin m → a, if y = Fin.append (preWires y) x then (1 : ℂ) else 0) =
        ∑ x : Fin m → a, if x = sufWires y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = sufWires y
      · subst hx
        simp [append_preWires_sufWires]
      · have hy : y ≠ Fin.append (preWires y) x := by
          intro hy
          apply hx
          funext j
          show x j = y (Fin.natAdd k j)
          rw [hy, Fin.append_right]
        simp [hx, hy]
    rw [h, Fintype.sum_ite_eq']
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hy : y ≠ Fin.append q x := by
      intro hy
      apply hq
      funext i
      show q i = y (Fin.castLE (Nat.le_add_right k m) i)
      rw [hy, Fin.append_left']
    exact ite_eq_right hy

/-- The family `embedFirst` is complete: summing its range projections gives the
identity on the `k + m` wires. -/
theorem sum_embedFirst_conjTranspose_mul_self {k m : ℕ} {a : Type} [Fintype a] [DecidableEq a] :
    (∑ q : Fin k → a, (embedFirst (m := m) q)ᴴ * embedFirst (m := m) q) = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, embedFirst,
    Matrix.one_apply, star_ite_one]
  have hq : ∀ q : Fin k → a,
      (∑ x : Fin m → a, (if y = Fin.append q x then (1 : ℂ) else 0) *
        (if y' = Fin.append q x then 1 else 0)) =
      (if y = y' then 1 else 0) * (if q = preWires y then 1 else 0) := by
    intro q
    have h1 : ∀ x : Fin m → a,
        (if y = Fin.append q x then (1 : ℂ) else 0) * (if y' = Fin.append q x then 1 else 0) =
          (if y = y' then 1 else 0) * (if y = Fin.append q x then 1 else 0) :=
      fun x => ite_mul_ite_eq y y' (Fin.append q x)
    simp_rw [h1, ← Finset.mul_sum]
    rw [sum_ite_append_eq, eq_comm]
  simp_rw [hq, ← Finset.mul_sum, Fintype.sum_ite_eq']
  simp

/-! ### Completeness of the records -/

/-- The embedding of the `k` tested wires into the `k + m` wires. -/
private def wireEmb (k m : ℕ) : Fin k ↪ Fin (k + m) where
  toFun i := ⟨i.val, by omega⟩
  inj' i i' h := by
    have hv := congrArg (Fin.val : Fin (k + m) → ℕ) h
    exact Fin.ext hv

private lemma testedWires_eq_map (k m : ℕ) :
    testedWires k (k + m) = Finset.univ.map (wireEmb k m) := by
  ext j
  simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hj
    exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.isLt

/-- Summing a wire operator over all the records distributes the sum over the
tested wires. -/
theorem sum_wireProd_testedWires {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]
    {k m : ℕ} (G : ι → CMatrix a) :
    (∑ u : Fin k → ι, wireProd (testedWires k (k + m))
      (fun j => if h : j.val < k then G (u ⟨j.val, h⟩) else 1)) =
    wireProd (testedWires k (k + m))
      (fun j => if _h : j.val < k then (∑ o : ι, G o) else 1) := by
  ext x y
  simp only [wireProd, Matrix.sum_apply]
  rw [← Finset.sum_mul]
  congr 1
  have hL : ∀ u : Fin k → ι,
      (∏ j ∈ testedWires k (k + m),
        (if h : j.val < k then G (u ⟨j.val, h⟩) else (1 : CMatrix a)) (x j) (y j)) =
      ∏ i : Fin k, G (u i) (x (wireEmb k m i)) (y (wireEmb k m i)) := by
    intro u
    rw [testedWires_eq_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (wireEmb k m i).val < k := i.isLt
    rw [dite_eq_left hi]
    rfl
  simp_rw [hL]
  have hR : (∏ j ∈ testedWires k (k + m),
      (if h : j.val < k then (∑ o : ι, G o) else (1 : CMatrix a)) (x j) (y j)) =
      ∏ i : Fin k, ∑ o : ι, G o (x (wireEmb k m i)) (y (wireEmb k m i)) := by
    rw [testedWires_eq_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (wireEmb k m i).val < k := i.isLt
    rw [dite_eq_left hi, Matrix.sum_apply]
  rw [hR]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => ι)
    (fun i (o : ι) => G o (x (wireEmb k m i)) (y (wireEmb k m i)))).symm

/-- Completeness of the records: the Gram operators `(recordOp KA u)ᴴ * recordOp KA u`
of all the records `u` sum to the identity. -/
theorem sum_recordOp_conjTranspose_mul_self {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) :
    (∑ u : Fin k → Fin cardA, (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u) = 1 := by
  have hcongr : ∀ u : Fin k → Fin cardA,
      (recordOp KA u)ᴴ * recordOp KA u =
        wireProd (testedWires k (k + m))
          (fun j => if h : j.val < k then (KA (u ⟨j.val, h⟩))ᴴ * KA (u ⟨j.val, h⟩) else 1) := by
    intro u
    simp only [recordOp, wireProd_conjTranspose, wireProd_mul]
    refine wireProd_congr fun j hj => ?_
    simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [dite_eq_left hj, dite_eq_left hj]
  simp_rw [hcongr]
  rw [sum_wireProd_testedWires (fun o => (KA o)ᴴ * KA o)]
  simp_rw [hKA]
  simp only [dite_eq_ite, ite_self]
  exact wireProd_one _

/-! ### The instrument that measures the tested wires -/

/-- The Heisenberg adjoint of the Kraus family of one record is the record
operator composed with its conjugate transpose. -/
private theorem krausAdjoint_wireKraus {a : Type} [Fintype a] [DecidableEq a] {cardA k m : ℕ}
    (KA : Fin cardA → CMatrix a) (u : Fin k → Fin cardA) :
    MatrixMap.krausAdjoint (wireKraus (m := m) KA u) (1 : CMatrix (Fin m → a)) =
      (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u := by
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one]
  have h : ∀ q : Fin k → a, (wireKraus (m := m) KA u q)ᴴ * wireKraus (m := m) KA u q =
      ((recordOp (m := m) KA u)ᴴ * ((embedFirst (m := m) q)ᴴ * embedFirst (m := m) q)) *
        recordOp (m := m) KA u := by
    intro q
    simp only [wireKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_embedFirst_conjTranspose_mul_self, Matrix.mul_one]

/-- The branches of `wireInstrument` are subnormalized: their Heisenberg
adjoints send the identity to the record operator. -/
private theorem sum_krausAdjoint_wireKraus {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) :
    (∑ u : Fin k → Fin cardA,
      MatrixMap.krausAdjoint (wireKraus (m := m) KA u) (1 : CMatrix (Fin m → a))) = 1 := by
  simp_rw [krausAdjoint_wireKraus]
  exact sum_recordOp_conjTranspose_mul_self KA hKA

/-- The Kraus family of the whole instrument is complete. -/
private theorem krausAdjoint_wireKraus_pair {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) :
    MatrixMap.krausAdjoint
      (fun p : (Fin k → Fin cardA) × (Fin k → a) => wireKraus (m := m) KA p.1 p.2)
      (1 : CMatrix (Fin m → a)) = 1 := by
  simp only [MatrixMap.krausAdjoint, Fintype.sum_prod_type]
  exact sum_krausAdjoint_wireKraus KA hKA

/-- "Measure the `k` tested wires with the Kraus family `KA`, discard them". -/
def wireInstrument {a : Type} [Fintype a] [DecidableEq a] {cardA k m : ℕ}
    (KA : Fin cardA → CMatrix a) (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) :
    FiniteInstrument (Fin (k + m) → a) (Fin m → a) (Fin k → Fin cardA) where
  branch u := MatrixMap.ofKraus (wireKraus (m := m) KA u)
  branchTraceNonincreasingCP u := by
    refine ⟨MatrixMap.ofKraus_isCompletelyPositive _, fun X hX => ?_⟩
    have hdual := MatrixMap.ofKraus_trace_duality (wireKraus (m := m) KA u) X
      (1 : CMatrix (Fin m → a))
    rw [Matrix.mul_one, krausAdjoint_wireKraus] at hdual
    have hre := congrArg Complex.re hdual
    have hP : ((1 : CMatrix (Fin (k + m) → a)) -
        (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u).PosSemidef := by
      have h1 : (1 : CMatrix (Fin (k + m) → a)) - (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u =
          ∑ u' : Fin k → Fin cardA, if u' = u then 0 else
            (recordOp (m := m) KA u')ᴴ * recordOp (m := m) KA u' := by
        have hsub : ∀ u' : Fin k → Fin cardA,
            (if u' = u then (0 : CMatrix (Fin (k + m) → a)) else
              (recordOp (m := m) KA u')ᴴ * recordOp (m := m) KA u') =
            (recordOp (m := m) KA u')ᴴ * recordOp (m := m) KA u' -
              (if u' = u then (recordOp (m := m) KA u')ᴴ * recordOp (m := m) KA u' else 0) := by
          intro u'
          by_cases h : u' = u <;> simp [h]
        simp_rw [hsub, Finset.sum_sub_distrib, ← sum_recordOp_conjTranspose_mul_self KA hKA,
          Fintype.sum_ite_eq']
      rw [h1]
      refine Matrix.posSemidef_sum Finset.univ fun u' _ => ?_
      by_cases h : u' = u
      · simp [h, Matrix.PosSemidef.zero]
      · simp only [h, ↓reduceIte]
        exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnonneg : 0 ≤ ((X * ((1 : CMatrix (Fin (k + m) → a)) -
        (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u)).trace).re :=
      cMatrix_trace_mul_posSemidef_re_nonneg hX hP
    have hcalc : ((X * ((1 : CMatrix (Fin (k + m) → a)) -
          (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u)).trace).re =
        X.trace.re - (X * ((recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u)).trace.re := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
    linarith
  total :=
    { map := MatrixMap.ofKraus
        (fun p : (Fin k → Fin cardA) × (Fin k → a) => wireKraus (m := m) KA p.1 p.2)
      completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
      tracePreserving :=
        MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _ (krausAdjoint_wireKraus_pair KA hKA)
      mapsPositive := MatrixMap.ofKraus_mapsPositive _ }
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    ext i j
    simp only [LinearMap.sum_apply, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sum_apply, Fintype.sum_prod_type]

/-! ### The local test in the function model -/

/-- The Kraus operator of one effect of a POVM: its positive square root. -/
def krausOfPOVM {x a : Type} [Fintype x] [Fintype a] [DecidableEq a] (M : POVM x a) (o : x) :
    CMatrix a := psdSqrt (M.effects o)

theorem krausOfPOVM_conjTranspose_mul_self {x a : Type} [Fintype x] [Fintype a] [DecidableEq a]
    (M : POVM x a) (o : x) :
    (krausOfPOVM M o)ᴴ * krausOfPOVM M o = M.effects o := by
  rw [krausOfPOVM, psdSqrt_isHermitian, psdSqrt_mul_self_of_posSemidef (M.pos o)]

/-- The Kraus operators of a POVM are complete. -/
theorem sum_krausOfPOVM_conjTranspose_mul_self {x a : Type} [Fintype x] [Fintype a] [DecidableEq a]
    (M : POVM x a) : (∑ o : x, (krausOfPOVM M o)ᴴ * krausOfPOVM M o) = 1 := by
  simp_rw [krausOfPOVM_conjTranspose_mul_self]
  exact M.sum_eq_one

/-- Two records, one for each laboratory, as one record of the product score. -/
def recordEquiv {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k : ℕ) :
    ((Fin k → Fin S.cardA) × (Fin k → Fin S.cardB)) ≃ (Fin k → Fin S.score.card) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin S.cardA) (fun _ => Fin S.cardB)).symm.trans
    (Equiv.arrowCongr (Equiv.refl (Fin k)) S.equiv)

/-- The instrument of Alice on the `k` tested wires, in the function model. -/
def aliceWireInstrument {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    FiniteInstrument (Fin (k + m) → a) (Fin m → a) (Fin k → Fin S.cardA) :=
  wireInstrument (k := k) (m := m) (krausOfPOVM S.povmA)
    (sum_krausOfPOVM_conjTranspose_mul_self S.povmA)

/-- The instrument of Bob on the `k` tested wires, in the function model. -/
def bobWireInstrument {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    FiniteInstrument (Fin (k + m) → b) (Fin m → b) (Fin k → Fin S.cardB) :=
  wireInstrument (k := k) (m := m) (krausOfPOVM S.povmB)
    (sum_krausOfPOVM_conjTranspose_mul_self S.povmB)

/-- The sequential local test as an instrument on the function model. -/
def testFun {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    FiniteInstrument (FunPair a b (k + m)) (FunPair a b m) (Fin k → Fin S.score.card) :=
  instrumentReindexOutcome
    (instrumentSeq
      ((aliceWireInstrument S k m).prodIdRight (R := Fin (k + m) → b))
      (fun _ => prodIdLeft (bobWireInstrument S k m) (a := Fin m → a)))
    (recordEquiv S k)

/-- The same test as an adaptive LOCC tree: Alice measures her `k` tested
halves, Bob measures his, the terminal node keeps the `m` remaining wires. -/
def localTestProtocolFun {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    MultiRoundLOCC (Fin (k + m) → a) (Fin (k + m) → b) (Fin m → a) (Fin m → b) :=
  .alice (aliceWireInstrument S k m) (fun _ => 0)
    (fun _ => .bob (bobWireInstrument S k m) (fun _ => 0)
      (fun _ => .terminal (Channel.idChannel _) (Channel.idChannel _)))

/-- The classical path of `localTestProtocolFun` with record `u`: Alice's branch
on her register, Bob's branch on his, then the two identity leaves. -/
def localTestBranchFun {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    MatrixMap (FunPair a b (k + m)) (FunPair a b m) :=
  ((Channel.idChannel (Fin m → a)).prod (Channel.idChannel (Fin m → b))).map.comp
    ((MatrixMap.kron (Channel.idChannel (Fin m → a)).map
        ((bobWireInstrument S k m).branch ((recordEquiv S k).symm u).2)).comp
      (MatrixMap.kron
        ((aliceWireInstrument S k m).branch ((recordEquiv S k).symm u).1)
        (Channel.idChannel (Fin (k + m) → b)).map))

/-! ### The tree and the instrument agree -/

private lemma idChannel_map_comp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma idChannel_map_comp_right {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The two identity leaves of the tree of `localTestProtocolFun` are absorbed by
the tensor product of the two branches. -/
private lemma kron_idChannel_idChannel_comp {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (Φ : MatrixMap a' a) (Ψ : MatrixMap b' b) :
    (MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel b).map).comp
      ((MatrixMap.kron (Channel.idChannel a).map Ψ).comp
        (MatrixMap.kron Φ (Channel.idChannel b').map)) =
    (MatrixMap.kron (Channel.idChannel a).map Ψ).comp
      (MatrixMap.kron Φ (Channel.idChannel b').map) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, MatrixMap.kron_comp_apply_general, idChannel_map_comp,
    idChannel_map_comp_right]

/-- The applied form of `kron_idChannel_idChannel_comp`. -/
private lemma kron_idChannel_idChannel_apply {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (Φ : MatrixMap a' a) (Ψ : MatrixMap b' b) (X : CMatrix (Prod a' b')) :
    MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel b).map
      (MatrixMap.kron (Channel.idChannel a).map Ψ (MatrixMap.kron Φ (Channel.idChannel b').map X)) =
    MatrixMap.kron (Channel.idChannel a).map Ψ (MatrixMap.kron Φ (Channel.idChannel b').map X) :=
  LinearMap.congr_fun (kron_idChannel_idChannel_comp Φ Ψ) X

private lemma kron_add_right {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ Γ : MatrixMap c d) :
    MatrixMap.kron Φ (Ψ + Γ) = MatrixMap.kron Φ Ψ + MatrixMap.kron Φ Γ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron]
  show (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
      X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
        (Ψ (Matrix.single jc jc' 1) i.2 j.2 + Γ (Matrix.single jc jc' 1) i.2 j.2)) =
    ((∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Γ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, Finset.sum_add_distrib]

private lemma kron_sum_right {a b c d ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι]
    (Φ : MatrixMap a b) (Ψ : ι → MatrixMap c d) :
    MatrixMap.kron Φ (∑ i, Ψ i) = ∑ i, MatrixMap.kron Φ (Ψ i) := by
  classical
  have hsum : ∀ s : Finset ι,
      MatrixMap.kron Φ (∑ i ∈ s, Ψ i) = ∑ i ∈ s, MatrixMap.kron Φ (Ψ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply LinearMap.ext
        intro X
        ext i j
        simp [MatrixMap.kron]
        rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [kron_add_right, ih]
  simpa using hsum Finset.univ

private lemma sup_const_zero {ι : Type} (s : Finset ι) : s.sup (fun _ => 0) = 0 := by
  refine le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)

/-- The total of the instrument `testFun` is the realization of the tree. -/
theorem testFun_total_eq_localTestProtocolFun {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (X : CMatrix (FunPair a b (k + m))) :
    (testFun S k m).total.map X = (localTestProtocolFun S k m).realization.map X := by
  simp only [testFun, localTestProtocolFun, instrumentReindexOutcome, instrumentSeq,
    Decoupling.LOCC.instrumentChannel, MultiRoundLOCC.realization, LinearMap.sum_apply,
    LinearMap.comp_apply, FiniteInstrument.prodIdRight_branch, prodIdLeft, Channel.prod]
  rw [← (bobWireInstrument S k m).sum_branch_eq_total]
  simp_rw [kron_sum_right, kron_idChannel_idChannel_apply, LinearMap.sum_apply]

/-- The tree of the local test consumes no Bell pair. -/
theorem localTestProtocolFun_maxBellCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    (localTestProtocolFun S k m).maxBellCost = 0 := by
  simp only [localTestProtocolFun, MultiRoundLOCC.maxBellCost, Nat.add_zero, sup_const_zero]

/-- Branch-wise form of the previous lemma (issue #21: `T'` must be built from
the tree): the branch of `testFun` with record `u` is the classical path of the
tree with record `u`. -/
theorem testFun_branch_eq_localTestBranchFun {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u = localTestBranchFun S k m u := by
  simp only [testFun, instrumentReindexOutcome_branch, instrumentSeq_branch,
    FiniteInstrument.prodIdRight_branch, prodIdLeft_branch, localTestBranchFun, Channel.prod]
  exact (kron_idChannel_idChannel_comp _ _).symm

/-- The realization of the tree is the sum of its classical paths. -/
theorem localTestProtocolFun_realization_eq_sum_branchFun {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    (localTestProtocolFun S k m).realization.map =
      ∑ u : Fin k → Fin S.score.card, localTestBranchFun S k m u := by
  apply LinearMap.ext
  intro X
  simp only [localTestProtocolFun, MultiRoundLOCC.realization, Decoupling.LOCC.instrumentChannel,
    LinearMap.sum_apply, LinearMap.comp_apply, FiniteInstrument.prodIdRight_branch,
    prodIdLeft_branch, Channel.prod, localTestBranchFun]
  simp_rw [kron_idChannel_idChannel_apply]
  rw [Equiv.sum_comp (recordEquiv S k).symm
    (fun p : (Fin k → Fin S.cardA) × (Fin k → Fin S.cardB) =>
      MatrixMap.kron (Channel.idChannel (Fin m → a)).map
        ((bobWireInstrument S k m).branch p.2)
        (MatrixMap.kron ((aliceWireInstrument S k m).branch p.1)
          (Channel.idChannel (Fin (k + m) → b)).map X))]
  simp_rw [Fintype.sum_prod_type]

/-! ### Prefixes, marginals and the transport to the interface register -/

/-- The Kraus operator of the prefix `v` of length `i` (both laboratories). -/
def prefixKraus {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB k m : ℕ} (KA : Fin cardA → CMatrix a) (KB : Fin cardB → CMatrix b)
    {i : ℕ} (v : Fin i → Fin cardA × Fin cardB) :
    CMatrix (FunPair a b (k + m)) :=
  Matrix.kronecker (prefixOp (k := k) (m := m) KA (fun j => (v j).1))
    (prefixOp (k := k) (m := m) KB (fun j => (v j).2))

/-- Regroup `(a × b) × (c × d)` as `(a × c) × (b × d)`. -/
def regroupEquiv (a b c d : Type) : Prod (Prod a b) (Prod c d) ≃ Prod (Prod a c) (Prod b d) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split off wire `i` of a wire configuration. -/
def wireSplit (a : Type) {n : ℕ} (i : Fin n) (h : 0 < n) :
    (Fin n → a) ≃ a × (Fin (n - 1) → a) :=
  ((finCongr (by omega : n - 1 + 1 = n)).arrowCongr (Equiv.refl a)).symm.trans
    (Fin.insertNthEquiv (fun _ : Fin (n - 1 + 1) => a) ⟨i.val, by omega⟩).symm

/-- Marginal of a matrix on `FunPair a b n` onto wire `i` (both laboratories). -/
def pairWireMarginal (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (X : CMatrix (FunPair a b n)) : CMatrix (Prod a b) :=
  QIT.partialTraceB (WireFam.matReindex
    (((wireSplit a i h).prodCongr (wireSplit b i h)).trans
      (regroupEquiv a (Fin (n - 1) → a) b (Fin (n - 1) → b))) X)

/-- Function model → `Pair a b (m + k)`, with the tested pairs first. -/
def pairTestedFirstEquiv (a b : Type) [DecidableEq a] [DecidableEq b] (k m : ℕ) :
    FunPair a b (k + m) ≃ Pair a b (m + k) :=
  (((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl a)).prodCongr
    ((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl b))).trans
    ((tensorPowerEquiv (a := a) (m + k)).symm.prodCongr (tensorPowerEquiv (a := b) (m + k)).symm)

/-- Function model → `Pair a b n`. -/
def pairFunEquiv (a b : Type) [DecidableEq a] [DecidableEq b] (n : ℕ) :
    FunPair a b n ≃ Pair a b n :=
  (tensorPowerEquiv (a := a) n).symm.prodCongr (tensorPowerEquiv (a := b) n).symm

/-! ### The completeness identity of the prefixes -/

/-- The indicator that the record `u` of length `k` extends the prefix `v` of
length `i ≤ k`. -/
def extendsPrefix {ι : Type} [DecidableEq ι] {k i : ℕ} (hi : i ≤ k) (v : Fin i → ι)
    (u : Fin k → ι) : ℂ :=
  ∏ j : Fin i, if u (Fin.castLE hi j) = v j then 1 else 0

/-- `extendsPrefix` is the indicator of the extension condition. -/
theorem extendsPrefix_eq_ite {ι : Type} [DecidableEq ι] {k i : ℕ} (hi : i ≤ k) (v : Fin i → ι)
    (u : Fin k → ι) :
    extendsPrefix hi v u = if (u ∘ Fin.castLE hi) = v then 1 else 0 := by
  unfold extendsPrefix
  by_cases h : (u ∘ Fin.castLE hi) = v
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj : u (Fin.castLE hi j) = v j := congrFun h j
    simp [hj]
  · rw [ite_eq_right h]
    have h' : ∃ j : Fin i, u (Fin.castLE hi j) ≠ v j := by
      by_contra hall
      exact h (funext fun j => by by_contra hne; exact hall ⟨j, hne⟩)
    obtain ⟨j, hj⟩ := h'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma prod_ite_mem_compl {n : ℕ} (S : Finset (Fin n)) (f g : Fin n → ℂ) :
    (∏ j ∈ S, f j) * (∏ j ∈ Sᶜ, g j) = ∏ j : Fin n, (if j ∈ S then f j else g j) := by
  rw [Finset.prod_ite]
  have h1 : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
  have h2 : Finset.univ.filter (fun j : Fin n => j ∉ S) = Sᶜ := by ext j; simp
  rw [h1, h2]

private lemma prod_fin_le {k i : ℕ} (hi : i ≤ k) (f : Fin k → ℂ) :
    (∏ j : Fin k, if j.val < i then f j else 1) = ∏ j : Fin i, f (Fin.castLE hi j) := by
  rw [Finset.prod_ite]
  have h1 : Finset.univ.filter (fun j : Fin k => j.val < i) =
      Finset.univ.map ⟨Fin.castLE hi, Fin.castLE_injective hi⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨j', rfl⟩
      exact j'.isLt
  rw [h1, Finset.prod_map]
  simp

private lemma prod_dite_fin_le {k i : ℕ} (hi : i ≤ k) (g : ∀ j : Fin k, j.val < i → ℂ) :
    (∏ j : Fin k, if h : j.val < i then g j h else 1) = ∏ j : Fin i, g (Fin.castLE hi j) j.isLt := by
  let f : Fin k → ℂ := fun j => if h : j.val < i then g j h else 1
  have hf : (∏ j : Fin k, if h : j.val < i then g j h else 1) =
      ∏ j : Fin k, if j.val < i then f j else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j.val < i
    · rw [dite_eq_left hj, ite_eq_left hj]
      dsimp only [f]
      rw [dite_eq_left hj]
    · rw [dite_eq_right hj, ite_eq_right hj]
  rw [hf, prod_fin_le hi f]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : (Fin.castLE hi j).val < i := j.isLt
  dsimp only [f]
  rw [dite_eq_left hj]

/-- `extendsPrefix` as a product over the tested wires. -/
private lemma extendsPrefix_eq_prod_testedWires {ι : Type} [DecidableEq ι] {k m i : ℕ} (hi : i ≤ k)
    (v : Fin i → ι) (u : Fin k → ι) :
    extendsPrefix hi v u = ∏ j ∈ testedWires k (k + m),
      if h : j.val < i then
        (if u ⟨j.val, lt_of_lt_of_le h hi⟩ = v ⟨j.val, h⟩ then (1 : ℂ) else 0) else 1 := by
  rw [testedWires_eq_map, Finset.prod_map]
  have h1 : (∏ j : Fin k, if h : (wireEmb k m j).val < i then
        (if u ⟨(wireEmb k m j).val, lt_of_lt_of_le h hi⟩ = v ⟨(wireEmb k m j).val, h⟩ then
          (1 : ℂ) else 0) else 1) =
      ∏ j : Fin k, if h : j.val < i then
        (if u ⟨j.val, lt_of_lt_of_le h hi⟩ = v ⟨j.val, h⟩ then (1 : ℂ) else 0) else 1 := rfl
  rw [h1, prod_dite_fin_le hi (fun j h =>
    if u ⟨j.val, lt_of_lt_of_le h hi⟩ = v ⟨j.val, h⟩ then (1 : ℂ) else 0)]
  rfl

private lemma sum_prod_testedWires {ι : Type} [Fintype ι] {k m : ℕ}
    (g : Fin (k + m) → ι → ℂ) :
    (∑ u : Fin k → ι, ∏ j ∈ testedWires k (k + m),
      if h : j.val < k then g j (u ⟨j.val, h⟩) else 0) =
    ∏ j ∈ testedWires k (k + m), ∑ o : ι, if _h : j.val < k then g j o else 0 := by
  have h1 : ∀ u : Fin k → ι, (∏ j ∈ testedWires k (k + m),
      if h : j.val < k then g j (u ⟨j.val, h⟩) else 0) =
      ∏ i : Fin k, g (wireEmb k m i) (u i) := by
    intro u
    rw [testedWires_eq_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (wireEmb k m i).val < k := i.isLt
    rw [dite_eq_left hi]
    rfl
  simp_rw [h1]
  have h2 : (∏ j ∈ testedWires k (k + m), ∑ o : ι, if h : j.val < k then g j o else 0) =
      ∏ i : Fin k, ∑ o : ι, g (wireEmb k m i) o := by
    rw [testedWires_eq_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun o _ => ?_
    have hi : (wireEmb k m i).val < k := i.isLt
    rw [dite_eq_left hi]
  rw [h2]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => ι) (fun i (o : ι) => g (wireEmb k m i) o)).symm

/-- Summing a wire operator over the records that extend a prefix `v` of length
`i` gives the wire operator of the prefix: the untested wires of the tested
block are summed out. -/
theorem sum_wireProd_testedWires_prefix {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]
    [DecidableEq ι]
    {k m : ℕ} (G : ι → CMatrix a) (hG : ∑ o : ι, G o = 1) {i : ℕ} (hi : i ≤ k) (v : Fin i → ι) :
    (∑ u : Fin k → ι, extendsPrefix hi v u •
      wireProd (testedWires k (k + m))
        (fun j => if h : j.val < k then G (u ⟨j.val, h⟩) else 1)) =
    wireProd (testedWires i (k + m))
      (fun j => if h : j.val < i then G (v ⟨j.val, h⟩) else 1) := by
  ext x y
  simp only [wireProd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hA : (∑ u : Fin k → ι, extendsPrefix hi v u *
      ((∏ j ∈ testedWires k (k + m),
          (if h : j.val < k then G (u ⟨j.val, h⟩) else (1 : CMatrix a)) (x j) (y j)) *
        (∏ j ∈ (testedWires k (k + m))ᶜ, if x j = y j then (1 : ℂ) else 0))) =
      (∑ u : Fin k → ι, extendsPrefix hi v u *
        ∏ j ∈ testedWires k (k + m),
          (if h : j.val < k then G (u ⟨j.val, h⟩) else (1 : CMatrix a)) (x j) (y j)) *
      (∏ j ∈ (testedWires k (k + m))ᶜ, if x j = y j then (1 : ℂ) else 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hB : (∑ u : Fin k → ι, extendsPrefix hi v u *
      ∏ j ∈ testedWires k (k + m),
        (if h : j.val < k then G (u ⟨j.val, h⟩) else (1 : CMatrix a)) (x j) (y j)) =
      ∏ j ∈ testedWires k (k + m), ∑ o : ι,
        G o (x j) (y j) *
          (if h : j.val < i then (if o = v ⟨j.val, h⟩ then (1 : ℂ) else 0) else 1) := by
    have hB1 : ∀ u : Fin k → ι, extendsPrefix hi v u *
        (∏ j ∈ testedWires k (k + m),
          (if h : j.val < k then G (u ⟨j.val, h⟩) else (1 : CMatrix a)) (x j) (y j)) =
        ∏ j ∈ testedWires k (k + m), if h : j.val < k then
          G (u ⟨j.val, h⟩) (x j) (y j) *
            (if h' : j.val < i then
              (if u ⟨j.val, lt_of_lt_of_le h' hi⟩ = v ⟨j.val, h'⟩ then (1 : ℂ) else 0) else 1)
        else 0 := by
      intro u
      rw [extendsPrefix_eq_prod_testedWires (m := m) hi v u, mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [dite_eq_left hj, dite_eq_left hj]
    simp_rw [hB1]
    rw [sum_prod_testedWires (fun j (o : ι) => G o (x j) (y j) *
      (if h : j.val < i then (if o = v ⟨j.val, h⟩ then (1 : ℂ) else 0) else 1))]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [dite_eq_left hj]
  have hC : (∏ j ∈ testedWires k (k + m), ∑ o : ι,
        G o (x j) (y j) *
          (if h : j.val < i then (if o = v ⟨j.val, h⟩ then (1 : ℂ) else 0) else 1)) =
      ∏ j ∈ testedWires k (k + m),
        if h : j.val < i then G (v ⟨j.val, h⟩) (x j) (y j)
        else if x j = y j then (1 : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : j.val < i
    · simp_rw [dite_eq_left h1]
      have hsum : (∑ o : ι, G o (x j) (y j) * (if o = v ⟨j.val, h1⟩ then (1 : ℂ) else 0)) =
          ∑ o : ι, if o = v ⟨j.val, h1⟩ then G o (x j) (y j) else 0 := by
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases ho : o = v ⟨j.val, h1⟩ <;> simp [ho]
      rw [hsum]
      exact Fintype.sum_ite_eq' (v ⟨j.val, h1⟩) (fun o => G o (x j) (y j))
    · simp_rw [dite_eq_right h1]
      have hsum : (∑ o : ι, G o (x j) (y j) * (1 : ℂ)) = (∑ o : ι, G o) (x j) (y j) := by
        rw [Matrix.sum_apply]
        exact Finset.sum_congr rfl fun o _ => mul_one _
      rw [hsum, hG, Matrix.one_apply]
  rw [hA, hB, hC, prod_ite_mem_compl, prod_ite_mem_compl]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h1 : j.val < i
  · have h2 : j.val < k := lt_of_lt_of_le h1 hi
    have hjS : j ∈ testedWires k (k + m) := by simp [testedWires, h2]
    have hjI : j ∈ testedWires i (k + m) := by simp [testedWires, h1]
    rw [ite_eq_left hjS, ite_eq_left hjI, dite_eq_left h1, dite_eq_left h1]
  · have hjI : j ∉ testedWires i (k + m) := by simp [testedWires, h1]
    rw [ite_eq_right hjI]
    by_cases h2 : j.val < k
    · have hjS : j ∈ testedWires k (k + m) := by simp [testedWires, h2]
      rw [ite_eq_left hjS, dite_eq_right h1]
    · have hjS : j ∉ testedWires k (k + m) := by simp [testedWires, h2]
      rw [ite_eq_right hjS]

/-- **The completeness identity of the prefixes.**  Summing the record
operators `recordOp KA u` over the records `u` that extend a prefix `v` of
length `i` gives the prefix operator `prefixOp KA v` composed with its
conjugate transpose. -/
theorem sum_recordOp_conjTranspose_mul_self_of_prefix {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) {i : ℕ} (hi : i ≤ k)
    (v : Fin i → Fin cardA) :
    (∑ u : Fin k → Fin cardA,
      if (u ∘ Fin.castLE hi) = v then
        (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u else 0) =
      (prefixOp (k := k) (m := m) KA v)ᴴ * prefixOp (k := k) (m := m) KA v := by
  have h1 : ∀ u : Fin k → Fin cardA,
      (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u =
        wireProd (testedWires k (k + m))
          (fun j => if h : j.val < k then (KA (u ⟨j.val, h⟩))ᴴ * KA (u ⟨j.val, h⟩) else 1) := by
    intro u
    simp only [recordOp, wireProd_conjTranspose, wireProd_mul]
    refine wireProd_congr fun j hj => ?_
    simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [dite_eq_left hj, dite_eq_left hj]
  have h2 : (∑ u : Fin k → Fin cardA,
      if (u ∘ Fin.castLE hi) = v then
        (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u else 0) =
      ∑ u : Fin k → Fin cardA, extendsPrefix hi v u •
        wireProd (testedWires k (k + m))
          (fun j => if h : j.val < k then (KA (u ⟨j.val, h⟩))ᴴ * KA (u ⟨j.val, h⟩) else 1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h1 u, extendsPrefix_eq_ite]
    by_cases h : (u ∘ Fin.castLE hi) = v
    · rw [ite_eq_left h, ite_eq_left h, one_smul]
    · rw [ite_eq_right h, ite_eq_right h, zero_smul]
  rw [h2, sum_wireProd_testedWires_prefix (G := fun o => (KA o)ᴴ * KA o) hKA hi v]
  simp only [prefixOp, wireProd_conjTranspose, wireProd_mul]
  refine wireProd_congr fun j hj => ?_
  simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [dite_eq_left hj, dite_eq_left hj]

/-- The Gram operators `(wireKraus KA u q)ᴴ * wireKraus KA u q` of one record `u`
sum to `(recordOp KA u)ᴴ * recordOp KA u`. -/
theorem sum_wireKraus_conjTranspose_mul_self {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a) (u : Fin k → Fin cardA) :
    (∑ q : Fin k → a, (wireKraus (m := m) KA u q)ᴴ * wireKraus (m := m) KA u q) =
      (recordOp (m := m) KA u)ᴴ * recordOp (m := m) KA u := by
  have h := krausAdjoint_wireKraus (m := m) KA u
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one] at h
  exact h

/-- The completeness identity of the prefixes for the Kraus operators
`wireKraus`: summing over the records that extend `v` and over the measured
values `q` gives `(prefixOp KA v)ᴴ * prefixOp KA v`. -/
theorem sum_wireKraus_conjTranspose_mul_self_of_prefix {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) {i : ℕ} (hi : i ≤ k)
    (v : Fin i → Fin cardA) :
    (∑ u : Fin k → Fin cardA,
      if (u ∘ Fin.castLE hi) = v then
        ∑ q : Fin k → a, (wireKraus (m := m) KA u q)ᴴ * wireKraus (m := m) KA u q else 0) =
      (prefixOp (k := k) (m := m) KA v)ᴴ * prefixOp (k := k) (m := m) KA v := by
  simp_rw [sum_wireKraus_conjTranspose_mul_self]
  exact sum_recordOp_conjTranspose_mul_self_of_prefix KA hKA hi v


/-! ### The Kraus form of the branch -/

/-- The identity channel is the Kraus map of the single operator `1`. -/
private theorem idChannel_map_eq_ofKraus {a : Type} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix a)) := rfl

/-- Composing with the identity channel on the left does nothing. -/
private theorem t11_idChannel_map_comp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Composing with the identity channel on the right does nothing. -/
private theorem t11_idChannel_map_comp_right {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The Kraus map of a matrix unit, entrywise. -/
private theorem ofKraus_single_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {κ : Type} [Fintype κ] (K : κ → Matrix b a ℂ) (i i' : a) (u u' : b) :
    MatrixMap.ofKraus K (Matrix.single i i' (1 : ℂ)) u u' = ∑ k, K k u i * star (K k u' i') := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]

/-- Reordering a sixfold sum: the order `(j, j', i, i', l, k)` of the entry
formula of `MatrixMap.kron` is the order `(k, l, r₁', r₂', r₁, r₂)` of the
entry formula of a Kraus map with Kronecker-product Kraus operators. -/
private theorem sum_six_rearrange {a c κ ι : Type} [Fintype a] [Fintype c] [Fintype κ] [Fintype ι]
    (T T' : c → c → a → a → ι → κ → ℂ) (h : ∀ j j' i i' l k, T j j' i i' l k = T' j j' i i' l k) :
    (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a, ∑ l : ι, ∑ k : κ, T j j' i i' l k) =
      (∑ k : κ, ∑ l : ι, ∑ r₁' : a, ∑ r₂' : c, ∑ r₁ : a, ∑ r₂ : c, T' r₂ r₂' r₁ r₁' l k) := by
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  simp only [h]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => Finset.sum_comm]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm]

/-- Entry formula of the Kronecker product of two Kraus-form maps. -/
private theorem kron_ofKraus_apply_entry {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {κ ι : Type} [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ) (L : ι → Matrix d c ℂ)
    (X : CMatrix (Prod a c)) (bd bd' : Prod b d) :
    MatrixMap.kron (MatrixMap.ofKraus K) (MatrixMap.ofKraus L) X bd bd' =
      ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
        X (i, j) (i', j') * (∑ k, K k bd.1 i * star (K k bd'.1 i')) *
          (∑ l, L l bd.2 j * star (L l bd'.2 j')) := by
  show (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * MatrixMap.ofKraus K (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        MatrixMap.ofKraus L (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2) = _
  simp only [ofKraus_single_apply]

/-- Entry formula of the Kraus map of a family of Kronecker products. -/
private theorem ofKraus_kronecker_apply_entry {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {κ ι : Type} [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ) (L : ι → Matrix d c ℂ)
    (X : CMatrix (Prod a c)) (bd bd' : Prod b d) :
    MatrixMap.ofKraus (fun p : κ × ι => Matrix.kronecker (K p.1) (L p.2)) X bd bd' =
      ∑ k : κ, ∑ l : ι, ∑ r₁' : a, ∑ r₂' : c, ∑ r₁ : a, ∑ r₂ : c,
        K k bd.1 r₁ * L l bd.2 r₂ * X (r₁, r₂) (r₁', r₂') *
          (star (L l bd'.2 r₂') * star (K k bd'.1 r₁')) := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, star_mul]
  simp_rw [Finset.sum_mul]

/-- The Kronecker product of two Kraus-form maps is the Kraus map of the
product family `p ↦ K p.1 ⊗ L p.2`. -/
private theorem kron_ofKraus_apply {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {κ ι : Type} [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ) (L : ι → Matrix d c ℂ)
    (X : CMatrix (Prod a c)) :
    MatrixMap.kron (MatrixMap.ofKraus K) (MatrixMap.ofKraus L) X =
      MatrixMap.ofKraus (fun p : κ × ι => Matrix.kronecker (K p.1) (L p.2)) X := by
  ext bd bd'
  rw [kron_ofKraus_apply_entry K L X bd bd', ofKraus_kronecker_apply_entry K L X bd bd']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_six_rearrange _ _ (fun j j' i i' l k => by ring)

/-- The branch of `testFun` is the Kraus map of the family of Kronecker
products `wireKraus KA uA qA ⊗ wireKraus KB uB qB`, indexed by the measured
values `qA`, `qB` of the `k` tested wires of the two laboratories. -/
theorem testFun_branch_eq_ofKraus {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u =
      MatrixMap.ofKraus (fun p : (Fin k → a) × (Fin k → b) =>
        Matrix.kronecker (wireKraus (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1 p.1)
          (wireKraus (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2 p.2)) := by
  rw [testFun_branch_eq_localTestBranchFun]
  have hcomp : ∀ X : CMatrix (FunPair a b (k + m)),
      localTestBranchFun S k m u X =
        MatrixMap.kron ((aliceWireInstrument S k m).branch ((recordEquiv S k).symm u).1)
          ((bobWireInstrument S k m).branch ((recordEquiv S k).symm u).2) X := by
    intro X
    simp only [localTestBranchFun, LinearMap.comp_apply, Channel.prod]
    rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general]
    simp only [t11_idChannel_map_comp, t11_idChannel_map_comp_right]
  refine LinearMap.ext (fun X => ?_)
  rw [hcomp X]
  rw [show (aliceWireInstrument S k m).branch ((recordEquiv S k).symm u).1 =
      MatrixMap.ofKraus (wireKraus (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1) from rfl,
    show (bobWireInstrument S k m).branch ((recordEquiv S k).symm u).2 =
      MatrixMap.ofKraus (wireKraus (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2) from rfl]
  exact kron_ofKraus_apply _ _ X

/-! ### The completeness identity of the prefixes, two laboratories -/

/-- The Kronecker product is linear in its right factor, entrywise. -/
private theorem sum_kronecker_right {a b : Type} [Fintype a] [Fintype b] {ι : Type} [Fintype ι]
    (A : CMatrix a) (B : ι → CMatrix b) :
    (∑ i, Matrix.kronecker A (B i)) = Matrix.kronecker A (∑ i, B i) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [Finset.mul_sum]

/-- The Kronecker product is linear in its left factor, entrywise. -/
private theorem sum_kronecker_left {a b : Type} [Fintype a] [Fintype b] {ι : Type} [Fintype ι]
    (A : ι → CMatrix a) (B : CMatrix b) :
    (∑ i, Matrix.kronecker (A i) B) = Matrix.kronecker (∑ i, A i) B := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]

/-- The Gram operators of the Kraus operators of one record in the two
laboratories sum to the Kronecker product of the two record Gram operators. -/
private theorem sum_kronecker_wireKraus_conjTranspose_mul_self {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {cardA cardB k m : ℕ} (KA : Fin cardA → CMatrix a)
    (KB : Fin cardB → CMatrix b) (uA : Fin k → Fin cardA) (uB : Fin k → Fin cardB) :
    (∑ q : (Fin k → a) × (Fin k → b),
      (Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2))ᴴ *
        Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2)) =
      Matrix.kronecker ((recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA)
        ((recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB) := by
  have hterm : ∀ q : (Fin k → a) × (Fin k → b),
      (Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2))ᴴ *
        Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2) =
      Matrix.kronecker ((wireKraus (m := m) KA uA q.1)ᴴ * wireKraus (m := m) KA uA q.1)
        ((wireKraus (m := m) KB uB q.2)ᴴ * wireKraus (m := m) KB uB q.2) := by
    intro q
    simp only [Matrix.kronecker, conjTranspose_kronecker, ← mul_kronecker_mul]
  simp only [hterm]
  simp only [Fintype.sum_prod_type, sum_kronecker_right, sum_kronecker_left,
    sum_wireKraus_conjTranspose_mul_self]

/-- **The completeness identity of the prefixes, two laboratories.**  Summing
the Gram operators of the Kraus operators `(wireKraus KA uA qA) ⊗ (wireKraus KB uB qB)`
over the measured values `qA`, `qB` and over the records `uA`, `uB` that
extend the prefixes `vA`, `vB` gives the Gram operator of the two prefix
operators. -/
theorem sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {cardA cardB k m i : ℕ}
    (KA : Fin cardA → CMatrix a) (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1)
    (KB : Fin cardB → CMatrix b) (hKB : ∑ o : Fin cardB, (KB o)ᴴ * KB o = 1)
    (hi : i ≤ k) (vA : Fin i → Fin cardA) (vB : Fin i → Fin cardB) :
    (∑ p : (Fin k → Fin cardA) × (Fin k → Fin cardB),
      if (p.1 ∘ Fin.castLE hi) = vA ∧ (p.2 ∘ Fin.castLE hi) = vB then
        ∑ q : (Fin k → a) × (Fin k → b),
          (Matrix.kronecker (wireKraus (m := m) KA p.1 q.1) (wireKraus (m := m) KB p.2 q.2))ᴴ *
            Matrix.kronecker (wireKraus (m := m) KA p.1 q.1) (wireKraus (m := m) KB p.2 q.2)
      else 0) =
      Matrix.kronecker ((prefixOp (k := k) (m := m) KA vA)ᴴ * prefixOp (k := k) (m := m) KA vA)
        ((prefixOp (k := k) (m := m) KB vB)ᴴ * prefixOp (k := k) (m := m) KB vB) := by
  have hterm : ∀ uA : Fin k → Fin cardA, ∀ uB : Fin k → Fin cardB,
      (if (uA ∘ Fin.castLE hi) = vA ∧ (uB ∘ Fin.castLE hi) = vB then
        ∑ q : (Fin k → a) × (Fin k → b),
          (Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2))ᴴ *
            Matrix.kronecker (wireKraus (m := m) KA uA q.1) (wireKraus (m := m) KB uB q.2)
      else 0) =
      (if (uA ∘ Fin.castLE hi) = vA then
        (if (uB ∘ Fin.castLE hi) = vB then
          Matrix.kronecker ((recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA)
            ((recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB)
        else 0)
      else 0) := by
    intro uA uB
    by_cases h1 : (uA ∘ Fin.castLE hi) = vA
    · by_cases h2 : (uB ∘ Fin.castLE hi) = vB
      · simp only [h1, h2, ite_true]
        exact sum_kronecker_wireKraus_conjTranspose_mul_self KA KB uA uB
      · simp [h1, h2]
    · simp [h1]
  have hinner : ∀ uA : Fin k → Fin cardA,
      (∑ uB : Fin k → Fin cardB,
        (if (uA ∘ Fin.castLE hi) = vA then
          (if (uB ∘ Fin.castLE hi) = vB then
            Matrix.kronecker ((recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA)
              ((recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB)
          else 0)
        else 0)) =
      (if (uA ∘ Fin.castLE hi) = vA then
        Matrix.kronecker ((recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA)
          (∑ uB : Fin k → Fin cardB, if (uB ∘ Fin.castLE hi) = vB then
            (recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB else 0)
      else 0) := by
    intro uA
    by_cases h1 : (uA ∘ Fin.castLE hi) = vA
    · simp only [h1, ite_true]
      rw [← sum_kronecker_right]
      exact Finset.sum_congr rfl fun uB _ => by
        by_cases h2 : (uB ∘ Fin.castLE hi) = vB <;> simp [h2]
    · simp [h1]
  have houter :
      (∑ uA : Fin k → Fin cardA,
        (if (uA ∘ Fin.castLE hi) = vA then
          Matrix.kronecker ((recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA)
            (∑ uB : Fin k → Fin cardB, if (uB ∘ Fin.castLE hi) = vB then
              (recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB else 0)
        else 0)) =
      Matrix.kronecker
        (∑ uA : Fin k → Fin cardA, if (uA ∘ Fin.castLE hi) = vA then
          (recordOp (m := m) KA uA)ᴴ * recordOp (m := m) KA uA else 0)
        (∑ uB : Fin k → Fin cardB, if (uB ∘ Fin.castLE hi) = vB then
          (recordOp (m := m) KB uB)ᴴ * recordOp (m := m) KB uB else 0) := by
    rw [← sum_kronecker_left]
    exact Finset.sum_congr rfl fun uA _ => by
      by_cases h1 : (uA ∘ Fin.castLE hi) = vA <;> simp [h1]
  rw [Fintype.sum_prod_type]
  simp only [hterm]
  simp_rw [hinner]
  rw [houter, sum_recordOp_conjTranspose_mul_self_of_prefix KA hKA hi vA,
    sum_recordOp_conjTranspose_mul_self_of_prefix KB hKB hi vB]

/-- The completeness identity of the prefixes in terms of `prefixKraus`. -/
theorem sum_prefixKraus_conjTranspose_mul_self_of_prefix {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {cardA cardB k m i : ℕ} (KA : Fin cardA → CMatrix a)
    (hKA : ∑ o : Fin cardA, (KA o)ᴴ * KA o = 1) (KB : Fin cardB → CMatrix b)
    (hKB : ∑ o : Fin cardB, (KB o)ᴴ * KB o = 1) (hi : i ≤ k) (v : Fin i → Fin cardA × Fin cardB) :
    (∑ p : (Fin k → Fin cardA) × (Fin k → Fin cardB),
      if (p.1 ∘ Fin.castLE hi) = (fun j => (v j).1) ∧ (p.2 ∘ Fin.castLE hi) = (fun j => (v j).2) then
        ∑ q : (Fin k → a) × (Fin k → b),
          (Matrix.kronecker (wireKraus (k := k) (m := m) KA p.1 q.1)
            (wireKraus (k := k) (m := m) KB p.2 q.2))ᴴ *
            Matrix.kronecker (wireKraus (k := k) (m := m) KA p.1 q.1)
              (wireKraus (k := k) (m := m) KB p.2 q.2)
      else 0) =
      (prefixKraus (k := k) (m := m) KA KB v)ᴴ * prefixKraus (k := k) (m := m) KA KB v := by
  have h := sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix (m := m) KA hKA KB hKB hi
    (fun j => (v j).1) (fun j => (v j).2)
  have hkron : ∀ (A : CMatrix (Fin (k + m) → a)) (B : CMatrix (Fin (k + m) → b)),
      (Matrix.kronecker A B)ᴴ * Matrix.kronecker A B =
        Matrix.kronecker (Aᴴ * A) (Bᴴ * B) := fun A B => by
    simp only [Matrix.kronecker, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [show prefixKraus (k := k) (m := m) KA KB v =
    Matrix.kronecker (prefixOp (k := k) (m := m) KA (fun j => (v j).1))
      (prefixOp (k := k) (m := m) KB (fun j => (v j).2)) from rfl]
  rw [hkron]
  exact h

/-! ### The mass of a prefix is the trace of the prefix state -/

/-- The equivalence `recordEquiv S k` pairs the two records wire by wire. -/
private theorem recordEquiv_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k : ℕ)
    (uA : Fin k → Fin S.cardA) (uB : Fin k → Fin S.cardB) (j : Fin k) :
    recordEquiv S k (uA, uB) j = S.equiv (uA j, uB j) := rfl

/-- The inverse of `recordEquiv S k` splits a record into its two coordinates. -/
private theorem recordEquiv_symm_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k : ℕ)
    (u : Fin k → Fin S.score.card) :
    (recordEquiv S k).symm u = ((fun j => (S.equiv.symm (u j)).1), fun j => (S.equiv.symm (u j)).2) := rfl

/-- The trace of a Kraus map with Kronecker-product Kraus operators is the
trace of the input against the sum of the Gram operators. -/
private theorem trace_ofKraus_kronecker {a b c d ι κ : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    (K : ι → Matrix b a ℂ) (L : κ → Matrix d c ℂ) (X : CMatrix (Prod a c)) :
    (MatrixMap.ofKraus (fun p : ι × κ => Matrix.kronecker (K p.1) (L p.2)) X).trace =
      (X * ∑ p : ι × κ,
        (Matrix.kronecker (K p.1) (L p.2))ᴴ * Matrix.kronecker (K p.1) (L p.2)).trace := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Cyclicity of the trace for a Kraus sandwich. -/
private theorem trace_mul_mul_conjTranspose {X : Type} [Fintype X] [DecidableEq X]
    (A B : CMatrix X) : (A * B * Aᴴ).trace = (B * (Aᴴ * A)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- The trace of the branch of `testFun` on a matrix `X` is the trace of `X`
against the Gram operator of the record, which is the Gram operator of the
two record operators. -/
private theorem testFun_branch_trace {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (X : CMatrix (FunPair a b (k + m))) (u : Fin k → Fin S.score.card) :
    ((testFun S k m).branch u X).trace =
      (X * Matrix.kronecker ((recordOp (m := m) (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1)ᴴ *
          recordOp (m := m) (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1)
        ((recordOp (m := m) (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2)ᴴ *
          recordOp (m := m) (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2)).trace := by
  rw [testFun_branch_eq_ofKraus, trace_ofKraus_kronecker,
    sum_kronecker_wireKraus_conjTranspose_mul_self]

/-- **The mass of a prefix is the trace of the prefix state.** -/
theorem mass_eq_trace_prefix {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (τ' : State (FunPair a b (k + m))) (i : ℕ) (hi : i ≤ k) (v : Fin i → Fin S.score.card) :
    SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re) hi v =
      (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) (fun j => S.equiv.symm (v j)) *
          τ'.matrix *
        (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) (fun j => S.equiv.symm (v j)))ᴴ).trace.re := by
  set v' : Fin i → Fin S.cardA × Fin S.cardB := fun j => S.equiv.symm (v j) with hv'
  -- the condition `take i hi u = v` on the record `u` is the pair of conditions on its coordinates
  have hcond : ∀ uA : Fin k → Fin S.cardA, ∀ uB : Fin k → Fin S.cardB,
      (SequentialTest.take i hi (recordEquiv S k (uA, uB)) = v) ↔
        ((uA ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧ (uB ∘ Fin.castLE hi) = (fun j => (v' j).2)) := by
    intro uA uB
    constructor
    · intro h
      have h' : (fun j => S.equiv (uA (Fin.castLE hi j), uB (Fin.castLE hi j))) = v := h
      have hj := fun j => congrArg S.equiv.symm (congrFun h' j)
      simp only [Equiv.symm_apply_apply] at hj
      exact ⟨funext fun j => congrArg Prod.fst (hj j), funext fun j => congrArg Prod.snd (hj j)⟩
    · rintro ⟨hA, hB⟩
      have e1 : ∀ j, uA (Fin.castLE hi j) = (v' j).1 := fun j => congrFun hA j
      have e2 : ∀ j, uB (Fin.castLE hi j) = (v' j).2 := fun j => congrFun hB j
      funext j
      show S.equiv (uA (Fin.castLE hi j), uB (Fin.castLE hi j)) = v j
      rw [e1 j, e2 j, Prod.mk.eta]
      exact S.equiv.apply_symm_apply (v j)
  simp only [SequentialTest.mass]
  rw [← Equiv.sum_comp (recordEquiv S k) (fun u : Fin k → Fin S.score.card =>
    if SequentialTest.take i hi u = v then ((testFun S k m).branch u τ'.matrix).trace.re else 0)]
  rw [Fintype.sum_prod_type]
  -- the trace of the branch against `τ'` is the trace against the Gram operator of the record
  have hterm : ∀ uA : Fin k → Fin S.cardA, ∀ uB : Fin k → Fin S.cardB,
      (if SequentialTest.take i hi (recordEquiv S k (uA, uB)) = v then
        ((testFun S k m).branch (recordEquiv S k (uA, uB)) τ'.matrix).trace.re
      else 0) =
      (if (uA ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧ (uB ∘ Fin.castLE hi) = (fun j => (v' j).2) then
        (τ'.matrix * ∑ q : (Fin k → a) × (Fin k → b),
          (Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) uA q.1)
            (wireKraus (m := m) (krausOfPOVM S.povmB) uB q.2))ᴴ *
          Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) uA q.1)
            (wireKraus (m := m) (krausOfPOVM S.povmB) uB q.2)).trace.re
      else 0) := by
    intro uA uB
    by_cases h : SequentialTest.take i hi (recordEquiv S k (uA, uB)) = v
    · rw [ite_eq_left h, ite_eq_left ((hcond uA uB).1 h), testFun_branch_trace, Equiv.symm_apply_apply,
      ← sum_kronecker_wireKraus_conjTranspose_mul_self, Matrix.mul_sum]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hcond uA uB).2 h'))]
  simp_rw [hterm]
  -- push the trace and the real part inside the indicators
  have hpush : (∑ uA : Fin k → Fin S.cardA, ∑ uB : Fin k → Fin S.cardB,
      if (uA ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧ (uB ∘ Fin.castLE hi) = (fun j => (v' j).2) then
        (τ'.matrix * ∑ q : (Fin k → a) × (Fin k → b),
          (Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) uA q.1)
            (wireKraus (m := m) (krausOfPOVM S.povmB) uB q.2))ᴴ *
          Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) uA q.1)
            (wireKraus (m := m) (krausOfPOVM S.povmB) uB q.2)).trace.re
      else 0) =
      (τ'.matrix * ∑ p : (Fin k → Fin S.cardA) × (Fin k → Fin S.cardB),
        if (p.1 ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧ (p.2 ∘ Fin.castLE hi) = (fun j => (v' j).2) then
          ∑ q : (Fin k → a) × (Fin k → b),
            (Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) p.1 q.1)
              (wireKraus (m := m) (krausOfPOVM S.povmB) p.2 q.2))ᴴ *
            Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) p.1 q.1)
              (wireKraus (m := m) (krausOfPOVM S.povmB) p.2 q.2)
        else 0).trace.re := by
    rw [Fintype.sum_prod_type]
    show _ = (τ'.matrix * ∑ p₁ : Fin k → Fin S.cardA, ∑ p₂ : Fin k → Fin S.cardB,
        if (p₁ ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧
          (p₂ ∘ Fin.castLE hi) = (fun j => (v' j).2) then
          ∑ q : (Fin k → a) × (Fin k → b),
            (Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) p₁ q.1)
              (wireKraus (m := m) (krausOfPOVM S.povmB) p₂ q.2))ᴴ *
            Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) p₁ q.1)
              (wireKraus (m := m) (krausOfPOVM S.povmB) p₂ q.2)
        else 0).trace.re
    conv_rhs => simp only [Matrix.mul_sum, mul_ite, mul_zero]
    simp only [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p_1 _ => ?_
    by_cases h : (p ∘ Fin.castLE hi) = (fun j => (v' j).1) ∧
      (p_1 ∘ Fin.castLE hi) = (fun j => (v' j).2)
    · rw [ite_eq_left h, ite_eq_left h, Matrix.mul_sum]
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  -- the completeness identity of the prefixes
  have hcomp := sum_prefixKraus_conjTranspose_mul_self_of_prefix (k := k) (m := m)
    (krausOfPOVM S.povmA) (sum_krausOfPOVM_conjTranspose_mul_self S.povmA)
    (krausOfPOVM S.povmB) (sum_krausOfPOVM_conjTranspose_mul_self S.povmB) hi v'
  have hfinal : (τ'.matrix *
      ((prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) v')ᴴ *
        prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) v')).trace.re =
      (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) v' * τ'.matrix *
        (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) v')ᴴ).trace.re := by
    rw [trace_mul_mul_conjTranspose]
  rw [hpush, hcomp, hfinal]

/-! ### Piani's conditional separability -/

private theorem trans_symm' {α β γ : Type} (e : α ≃ β) (f : β ≃ γ) :
    (e.trans f).symm = f.symm.trans e.symm := rfl

private theorem prodCongr_trans' {α β γ δ α' β' : Type} {_γ' _δ' : Type} (e₁ : α ≃ β) (e₂ : γ ≃ δ)
    (f₁ : β ≃ α') (f₂ : δ ≃ β') :
    (e₁.prodCongr e₂).trans (f₁.prodCongr f₂) = (e₁.trans f₁).prodCongr (e₂.trans f₂) := rfl

/-- The inverse of `pairTestedFirstEquiv` is a product of two relabellings. -/
private theorem pairTestedFirstEquiv_symm (a b : Type) [DecidableEq a] [DecidableEq b] (k m : ℕ) :
    (pairTestedFirstEquiv a b k m).symm =
      ((tensorPowerEquiv (a := a) (m + k)).trans
          ((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl a)).symm).prodCongr
        ((tensorPowerEquiv (a := b) (m + k)).trans
          ((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl b)).symm) := by
  simp only [pairTestedFirstEquiv, trans_symm', Equiv.prodCongr_symm, Equiv.symm_symm,
    prodCongr_trans']

/-- The matrix of a separable state of `Pair a b (m + k)`, read in the function
model with the tested pairs first, is subnormalized separable. -/
private theorem subSeparable_reindex_pairTestedFirst {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m k : ℕ} {τ : State (Pair a b (m + k))}
    (hτ : τ ∈ separableSet a b (m + k)) :
    SubSeparable ((τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix) := by
  rw [pairTestedFirstEquiv_symm]
  exact subSeparable_reindex _ _ (subSeparable_of_isSeparable hτ)

/-- **Every branch of `testFun` maps a separable input to a subnormalized
separable matrix** (Piani's conditional separability, lines 1012–1014, 1038). -/
theorem branch_subSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    {τ : State (Pair a b (m + k))} (hτ : τ ∈ separableSet a b (m + k))
    (u : Fin k → Fin S.score.card) :
    SubSeparable ((testFun S k m).branch u (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix) := by
  have : Nonempty a := ρ.nonempty.map Prod.fst
  have : Nonempty b := ρ.nonempty.map Prod.snd
  have hX := subSeparable_reindex_pairTestedFirst hτ
  rw [testFun_branch_eq_ofKraus]
  show SubSeparable (∑ p : (Fin k → a) × (Fin k → b),
    Matrix.kronecker (wireKraus (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1 p.1)
        (wireKraus (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2 p.2) *
      (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix *
      (Matrix.kronecker (wireKraus (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1 p.1)
        (wireKraus (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2 p.2))ᴴ)
  exact subSeparable_sum _ fun p => subSeparable_kron_sandwich
    (wireKraus (m := m) (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1 p.1)
    (wireKraus (m := m) (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2 p.2) hX

/-- **The wire-`i` marginal of a subnormalized separable matrix is subnormalized
separable**: discarding one register from each side of the cut. -/
private theorem subSeparable_pairWireMarginal {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {n : ℕ} (i : Fin n) (h : 0 < n) {X : CMatrix (FunPair a b n)}
    (hX : SubSeparable X) : SubSeparable (pairWireMarginal a b i h X) :=
  subSeparable_discardSecondPair (subSeparable_reindex _ _ hX)

/-! ### The single-wire Fubini identity -/

/-- The operator acting by `F` on the pair-wire `i` and by the identity on the
other wires. -/
def pairWireOp {n : ℕ} {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (i : Fin n) (F : CMatrix (Prod a b)) : CMatrix (FunPair a b n) :=
  fun x y => F (x.1 i, x.2 i) (y.1 i, y.2 i) *
    ∏ j : Fin n, if j = i then (1 : ℂ) else if (x.1 j, x.2 j) = (y.1 j, y.2 j) then 1 else 0

private def splitEquiv (a b : Type) {n : ℕ} (i : Fin n) (h : 0 < n) :
    FunPair a b n ≃ (Prod a b) × FunPair a b (n - 1) :=
  ((wireSplit a i h).prodCongr (wireSplit b i h)).trans
    (regroupEquiv a (Fin (n - 1) → a) b (Fin (n - 1) → b))

/-- `wireSplit` at its own pivot. -/
private theorem wireSplit_symm_self {a : Type} {n : ℕ} (i : Fin n) (h : 0 < n) (u : a)
    (r : Fin (n - 1) → a) : (wireSplit a i h).symm (u, r) i = u := by
  show Fin.insertNth (α := fun _ : Fin (n - 1 + 1) => a) (⟨i.val, by omega⟩) u r
      (Fin.cast (by omega : n = n - 1 + 1) i) = u
  rw [show (Fin.cast (by omega : n = n - 1 + 1) i : Fin (n - 1 + 1)) = ⟨i.val, by omega⟩ from rfl]
  exact Fin.insertNth_apply_same _ _ _

/-- `wireSplit` at the image of the pivot's `succAbove`. -/
private theorem wireSplit_symm_succAbove {a : Type} {n : ℕ} (i : Fin n) (h : 0 < n) (u : a)
    (r : Fin (n - 1) → a) (j : Fin (n - 1)) :
    (wireSplit a i h).symm (u, r) (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)) =
      r j := by
  show Fin.insertNth (α := fun _ : Fin (n - 1 + 1) => a) (⟨i.val, by omega⟩) u r
      (Fin.cast (by omega : n = n - 1 + 1) (Fin.cast (by omega : n - 1 + 1 = n)
        ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j))) = r j
  rw [show (Fin.cast (by omega : n = n - 1 + 1) (Fin.cast (by omega : n - 1 + 1 = n)
        ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)) : Fin (n - 1 + 1)) =
      (⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j from rfl]
  exact Fin.insertNth_apply_succAbove _ _ _ _

private theorem splitEquiv_symm_apply {a b : Type} {n : ℕ} (i : Fin n) (h : 0 < n)
    (v : Prod a b) (r : FunPair a b (n - 1)) :
    (splitEquiv a b i h).symm (v, r) = ((wireSplit a i h).symm (v.1, r.1), (wireSplit b i h).symm (v.2, r.2)) := rfl

private theorem splitEquiv_symm_fst_self {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (v : Prod a b) (r : FunPair a b (n - 1)) :
    ((splitEquiv a b i h).symm (v, r)).1 i = v.1 := by
  rw [splitEquiv_symm_apply]
  exact wireSplit_symm_self i h _ _

private theorem splitEquiv_symm_snd_self {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (v : Prod a b) (r : FunPair a b (n - 1)) :
    ((splitEquiv a b i h).symm (v, r)).2 i = v.2 := by
  rw [splitEquiv_symm_apply]
  exact wireSplit_symm_self i h _ _

private theorem splitEquiv_symm_fst_succAbove {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (v : Prod a b) (r : FunPair a b (n - 1)) (j : Fin (n - 1)) :
    ((splitEquiv a b i h).symm (v, r)).1 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)) =
      r.1 j := by
  rw [splitEquiv_symm_apply]
  exact wireSplit_symm_succAbove i h _ _ _

private theorem splitEquiv_symm_snd_succAbove {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (v : Prod a b) (r : FunPair a b (n - 1)) (j : Fin (n - 1)) :
    ((splitEquiv a b i h).symm (v, r)).2 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)) =
      r.2 j := by
  rw [splitEquiv_symm_apply]
  exact wireSplit_symm_succAbove i h _ _ _

private theorem prod_ite_eq' {α β : Type} [Fintype α] [DecidableEq β] (x y : α → β) :
    (∏ j : α, if x j = y j then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp (fun hall => h (funext hall))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), ite_eq_right h]

/-- The indicator product of `pairWireOp`, read in the split coordinates. -/
private theorem splitEquiv_prod_ite {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (v v' : Prod a b) (r r' : FunPair a b (n - 1)) :
    (∏ j : Fin n, if j = i then (1 : ℂ) else
        if (((splitEquiv a b i h).symm (v', r')).1 j, ((splitEquiv a b i h).symm (v', r')).2 j) =
            (((splitEquiv a b i h).symm (v, r)).1 j, ((splitEquiv a b i h).symm (v, r)).2 j) then 1 else 0) =
      if r' = r then 1 else 0 := by
  rw [← Equiv.prod_comp (finCongr (by omega : n - 1 + 1 = n))]
  show (∏ j : Fin (n - 1 + 1), if Fin.cast (by omega : n - 1 + 1 = n) j = i then (1 : ℂ) else
      if (((splitEquiv a b i h).symm (v', r')).1 (Fin.cast (by omega : n - 1 + 1 = n) j),
            ((splitEquiv a b i h).symm (v', r')).2 (Fin.cast (by omega : n - 1 + 1 = n) j)) =
          (((splitEquiv a b i h).symm (v, r)).1 (Fin.cast (by omega : n - 1 + 1 = n) j),
            ((splitEquiv a b i h).symm (v, r)).2 (Fin.cast (by omega : n - 1 + 1 = n) j)) then 1 else 0) =
    if r' = r then 1 else 0
  rw [Fin.prod_univ_succAbove (fun j : Fin (n - 1 + 1) => if Fin.cast (by omega : n - 1 + 1 = n) j = i then (1 : ℂ) else
      if (((splitEquiv a b i h).symm (v', r')).1 (Fin.cast (by omega : n - 1 + 1 = n) j),
            ((splitEquiv a b i h).symm (v', r')).2 (Fin.cast (by omega : n - 1 + 1 = n) j)) =
          (((splitEquiv a b i h).symm (v, r)).1 (Fin.cast (by omega : n - 1 + 1 = n) j),
            ((splitEquiv a b i h).symm (v, r)).2 (Fin.cast (by omega : n - 1 + 1 = n) j)) then 1 else 0)
    (⟨i.val, by omega⟩)]
  have hp : (Fin.cast (by omega : n - 1 + 1 = n) (⟨i.val, by omega⟩ : Fin (n - 1 + 1)) : Fin n) = i := rfl
  rw [hp, ite_eq_left (Eq.refl i), one_mul]
  have hprod : (∏ j : Fin (n - 1),
      if Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j) = i then (1 : ℂ) else
        if (((splitEquiv a b i h).symm (v', r')).1 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)),
              ((splitEquiv a b i h).symm (v', r')).2 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j))) =
            (((splitEquiv a b i h).symm (v, r)).1 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j)),
              ((splitEquiv a b i h).symm (v, r)).2 (Fin.cast (by omega : n - 1 + 1 = n) ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j))) then 1 else 0) =
      ∏ j : Fin (n - 1), if ((r'.1 j, r'.2 j) : Prod a b) = (r.1 j, r.2 j) then (1 : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [splitEquiv_symm_fst_succAbove, splitEquiv_symm_snd_succAbove, Prod.mk.injEq]
    rw [ite_eq_right (fun hj => by
      have hne : ((⟨i.val, by omega⟩ : Fin (n - 1 + 1)).succAbove j) ≠ ⟨i.val, by omega⟩ := Fin.succAbove_ne _ _
      exact hne (Fin.ext (congrArg (fun x : Fin n => x.val) hj)))]
  rw [hprod, prod_ite_eq']
  by_cases hr : r' = r
  · simp [hr]
  · have hne : (fun j => (r'.1 j, r'.2 j)) ≠ (fun j => (r.1 j, r.2 j)) := by
      intro h
      exact hr (Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (funext fun j => congrArg Prod.snd (congrFun h j)))
    simp [hr, hne]

/-- In the split coordinates, `pairWireOp i F` is the Kronecker product `F ⊗ 1`. -/
private theorem matReindex_splitEquiv_pairWireOp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {n : ℕ} (i : Fin n) (h : 0 < n) (F : CMatrix (Prod a b)) :
    WireFam.matReindex (splitEquiv a b i h) (pairWireOp i F) =
      Matrix.kronecker F (1 : CMatrix (FunPair a b (n - 1))) := by
  ext ⟨v, r⟩ ⟨v', r'⟩
  simp only [WireFam.matReindex_apply, pairWireOp, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [splitEquiv_symm_fst_self i h, splitEquiv_symm_snd_self i h, splitEquiv_symm_fst_self i h,
    splitEquiv_symm_snd_self i h, splitEquiv_prod_ite i h]

/-- `pairWireMarginal` is the partial trace over the other wires, read in the
split coordinates. -/
private theorem pairWireMarginal_eq {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} (i : Fin n) (h : 0 < n) (Y : CMatrix (FunPair a b n)) :
    pairWireMarginal a b i h Y = QIT.partialTraceB (WireFam.matReindex (splitEquiv a b i h) Y) := rfl

/-- **The single-wire Fubini identity.** -/
private theorem trace_mul_pairWireOp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} (i : Fin n) (h : 0 < n) (Y : CMatrix (FunPair a b n)) (F : CMatrix (Prod a b)) :
    (Y * pairWireOp i F).trace = ((pairWireMarginal a b i h Y) * F).trace := by
  have h1 : (Y * pairWireOp i F).trace =
      (WireFam.matReindex (splitEquiv a b i h) Y * Matrix.kronecker F (1 : CMatrix (FunPair a b (n - 1)))).trace := by
    rw [← matReindex_splitEquiv_pairWireOp i h, ← WireFam.matReindex_mul, WireFam.matReindex_trace]
  rw [h1, pairWireMarginal_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, QIT.partialTraceB, Finset.sum_mul]
  set Z : CMatrix ((Prod a b) × FunPair a b (n - 1)) := WireFam.matReindex (splitEquiv a b i h) Y with hZ
  set G : (Prod a b) × FunPair a b (n - 1) → (Prod a b) × FunPair a b (n - 1) → ℂ :=
    fun p p' => Z p p' * (F p'.1 p.1 * if p'.2 = p.2 then 1 else 0) with hG
  set H : Prod a b → Prod a b → ℂ :=
    fun v v' => ∑ r : FunPair a b (n - 1), Z (v, r) (v', r) * F v' v with hH
  show (∑ p : (Prod a b) × FunPair a b (n - 1), ∑ p' : (Prod a b) × FunPair a b (n - 1), G p p') =
    (∑ v : Prod a b, ∑ v' : Prod a b, H v v')
  rw [Fintype.sum_prod_type (α₁ := Prod a b) (α₂ := FunPair a b (n - 1))]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fintype.sum_prod_type (α₁ := Prod a b) (α₂ := FunPair a b (n - 1))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  simp only [hH]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [hG]
  simp_rw [← mul_assoc, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Injectivity of `WireFam.matReindex` along an equivalence. -/
private theorem matReindex_injective {ι κ : Type} (e : ι ≃ κ) {M N : CMatrix ι}
    (h : WireFam.matReindex e M = WireFam.matReindex e N) : M = N := by
  rw [← WireFam.matReindex_symm_matReindex e M, ← WireFam.matReindex_symm_matReindex e N, h]

/-- The conjugate transpose of `pairWireOp i F` is `pairWireOp i Fᴴ`. -/
private theorem pairWireOp_conjTranspose {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} (i : Fin n) (h : 0 < n) (F : CMatrix (Prod a b)) :
    (pairWireOp i F)ᴴ = pairWireOp i (Fᴴ) := by
  refine matReindex_injective (splitEquiv a b i h) ?_
  rw [WireFam.matReindex_conjTranspose, matReindex_splitEquiv_pairWireOp i h,
    matReindex_splitEquiv_pairWireOp i h]
  simp only [Matrix.kronecker, conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- `pairWireOp i` is multiplicative. -/
private theorem pairWireOp_mul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ}
    (i : Fin n) (h : 0 < n) (F G : CMatrix (Prod a b)) :
    pairWireOp i F * pairWireOp i G = pairWireOp i (F * G) := by
  refine matReindex_injective (splitEquiv a b i h) ?_
  rw [WireFam.matReindex_mul, matReindex_splitEquiv_pairWireOp i h,
    matReindex_splitEquiv_pairWireOp i h, matReindex_splitEquiv_pairWireOp i h]
  simp only [Matrix.kronecker, ← mul_kronecker_mul, mul_one]

/-! ### The prefix decomposition and the conditional mean -/

private theorem sum_mul_ite_single {a : Type} [Fintype a] [DecidableEq a] (f : a → ℂ) (i : a) :
    (∑ q : a, f q * (if q = i then (1 : ℂ) else 0)) = f i := by
  simp only [mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq' i f

private theorem sum_ite_single_mul {a : Type} [Fintype a] [DecidableEq a] (f : a → ℂ) (i : a) :
    (∑ q : a, (if i = q then (1 : ℂ) else 0) * f q) = f i := by
  simp only [ite_mul, one_mul, zero_mul]
  exact Fintype.sum_ite_eq i f

private theorem t11_sum_ite_mul_ite {a : Type} [Fintype a] [DecidableEq a] (x y : a) :
    (∑ w : a, (if x = w then (1 : ℂ) else 0) * (if w = y then 1 else 0)) =
      if x = y then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

/-- The product of two wire operators living on disjoint sets of wires is the
wire operator of the union, acting by the first family on its wires and by the
second family on the others. -/
private theorem wireProd_mul_disjoint {n : ℕ} {a : Type} [Fintype a] [DecidableEq a]
    (S T : Finset (Fin n)) (hST : Disjoint S T) (F G : Fin n → CMatrix a) :
    wireProd S F * wireProd T G = wireProd (S ∪ T) (fun j => if j ∈ S then F j else G j) := by
  ext x y
  simp only [Matrix.mul_apply, wireProd_apply, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (κ := fun _ : Fin n => a) (fun j (w : a) =>
    (if j ∈ S then F j (x j) w else if x j = w then (1 : ℂ) else 0) *
      (if j ∈ T then G j w (y j) else if w = y j then 1 else 0))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T
  · exact absurd (Finset.disjoint_left.1 hST hjS hjT) (by simp)
  · simp only [ite_eq_left hjS, ite_eq_right hjT, Finset.mem_union, ite_eq_left (Or.inl hjS)]
    exact sum_mul_ite_single _ _
  · simp only [ite_eq_right hjS, ite_eq_left hjT, Finset.mem_union, ite_eq_left (Or.inr hjT)]
    exact sum_ite_single_mul _ _
  · simp only [ite_eq_right hjS, ite_eq_right hjT, Finset.mem_union,
      ite_eq_right (fun h : j ∈ S ∨ j ∈ T => h.elim hjS hjT)]
    exact t11_sum_ite_mul_ite _ _

/-- The prefix operator of a record extended by one outcome is the wire
operator of that outcome on the next wire, composed with the prefix operator
of the record. -/
private theorem prefixOp_snoc {a : Type} [Fintype a] [DecidableEq a] {cardA k m i : ℕ}
    (KA : Fin cardA → CMatrix a) (v : Fin i → Fin cardA) (o : Fin cardA) (hi : i < k) :
    prefixOp (k := k) (m := m) KA (Fin.snoc v o) =
      wireProd ({⟨i, by omega⟩} : Finset (Fin (k + m))) (fun _ => KA o) * prefixOp (k := k) (m := m) KA v := by
  have hdisj : Disjoint ({⟨i, by omega⟩} : Finset (Fin (k + m))) (testedWires i (k + m)) := by
    simp [testedWires]
  simp only [prefixOp]
  rw [wireProd_mul_disjoint _ _ hdisj]
  have hunion : ({⟨i, by omega⟩} : Finset (Fin (k + m))) ∪ testedWires i (k + m) =
      testedWires (i + 1) (k + m) := by
    ext j
    simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hunion]
  apply wireProd_congr
  intro j hj
  simp only [testedWires, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [dite_eq_left hj]
  simp only [Finset.mem_singleton]
  by_cases hji : j.val < i
  · rw [ite_eq_right (fun h => by
        have hj' : j.val = i := by simpa using congrArg Fin.val h
        omega)]
    have hsnoc : Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA) v o ⟨j.val, hj⟩ =
        v ⟨j.val, hji⟩ := by
      rw [show (⟨j.val, hj⟩ : Fin (i + 1)) = Fin.castSucc ⟨j.val, hji⟩ from Fin.ext rfl]
      exact Fin.snoc_castSucc _ _ _
    rw [hsnoc, dite_eq_left hji]
  · have hji' : j.val = i := by omega
    rw [ite_eq_left (show j = ⟨i, by omega⟩ from Fin.ext hji')]
    have hsnoc : Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA) v o ⟨j.val, hj⟩ = o := by
      rw [show (⟨j.val, hj⟩ : Fin (i + 1)) = Fin.last i from Fin.ext hji']
      exact Fin.snoc_last _ _
    rw [hsnoc]

/-- A singleton wire operator, factored as the single-wire value times the
indicator product of the other wires. -/
private theorem wireProd_singleton_apply {n : ℕ} {a : Type} [Fintype a] [DecidableEq a]
    (i' : Fin n) (K : CMatrix a) (x y : Fin n → a) :
    wireProd ({i'} : Finset (Fin n)) (fun _ => K) x y =
      K (x i') (y i') * ∏ j : Fin n, (if j = i' then (1 : ℂ) else if x j = y j then 1 else 0) := by
  simp only [wireProd_apply, Finset.mem_singleton]
  have h : ∀ j : Fin n,
      (if j = i' then K (x j) (y j) else if x j = y j then (1 : ℂ) else 0) =
        (if j = i' then K (x i') (y i') else 1) *
          (if j = i' then (1 : ℂ) else if x j = y j then 1 else 0) := by
    intro j
    by_cases hj : j = i' <;> simp [hj]
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The Kraus operators of a single wire of both laboratories, as a pair-wire operator. -/
private theorem kronecker_wireProd_singleton {n : ℕ} {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (i' : Fin n) (K : CMatrix a) (L : CMatrix b) :
    Matrix.kronecker (wireProd ({i'} : Finset (Fin n)) (fun _ => K)) (wireProd ({i'} : Finset (Fin n)) (fun _ => L)) =
      pairWireOp i' (Matrix.kronecker K L) := by
  ext ⟨x₁, x₂⟩ ⟨x₁', x₂'⟩
  simp only [Matrix.kronecker, pairWireOp]
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, wireProd_singleton_apply,
    wireProd_singleton_apply]
  show (K (x₁ i') (x₁' i') * ∏ j, (if j = i' then (1 : ℂ) else if x₁ j = x₁' j then 1 else 0)) *
      (L (x₂ i') (x₂' i') * ∏ j, (if j = i' then (1 : ℂ) else if x₂ j = x₂' j then 1 else 0)) =
    (K (x₁ i') (x₁' i') * L (x₂ i') (x₂' i')) *
      (∏ j, (if j = i' then (1 : ℂ) else if (x₁ j, x₂ j) = (x₁' j, x₂' j) then 1 else 0))
  have h : ∀ j : Fin n, (if j = i' then (1 : ℂ) else if (x₁ j, x₂ j) = (x₁' j, x₂' j) then 1 else 0) =
      (if j = i' then (1 : ℂ) else if x₁ j = x₁' j then 1 else 0) *
        (if j = i' then (1 : ℂ) else if x₂ j = x₂' j then 1 else 0) := by
    intro j
    by_cases hj : j = i'
    · simp [hj]
    · simp only [hj, ↓reduceIte, Prod.mk.injEq]
      by_cases h1 : x₁ j = x₁' j <;> by_cases h2 : x₂ j = x₂' j <;> simp [h1, h2]
  simp_rw [h, Finset.prod_mul_distrib]
  ring

/-- **The prefix decomposition.**  The prefix Kraus operator of a record
extended by one outcome `o` is the pair-wire operator of `KA o.1 ⊗ KB o.2` on
the wire `i`, composed with the prefix Kraus operator of the record. -/
theorem prefixKraus_snoc {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB k m i : ℕ} (KA : Fin cardA → CMatrix a) (KB : Fin cardB → CMatrix b)
    (v : Fin i → Fin cardA × Fin cardB) (o : Fin cardA × Fin cardB) (hi : i < k) :
    prefixKraus (k := k) (m := m) KA KB (Fin.snoc v o) =
      pairWireOp (⟨i, by omega⟩ : Fin (k + m)) (Matrix.kronecker (KA o.1) (KB o.2)) *
        prefixKraus (k := k) (m := m) KA KB v := by
  have key : ∀ j : Fin (i + 1), j = Fin.last i ∨ ∃ h : j.val < i, j = Fin.castSucc ⟨j.val, h⟩ := by
    intro ⟨j, hj⟩
    by_cases hj' : j < i
    · exact Or.inr ⟨hj', Fin.ext rfl⟩
    · exact Or.inl (Fin.ext (by simp only [Fin.val_last]; omega))
  have hA : ∀ j : Fin (i + 1),
      (Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA × Fin cardB) v o j).1 =
        Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA) (fun j => (v j).1) o.1 j := by
    intro j
    rcases key j with hj | ⟨hj', hj⟩
    · rw [hj, Fin.snoc_last _ _, Fin.snoc_last _ _]
    · rw [hj, Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _]
  have hB : ∀ j : Fin (i + 1),
      (Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA × Fin cardB) v o j).2 =
        Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardB) (fun j => (v j).2) o.2 j := by
    intro j
    rcases key j with hj | ⟨hj', hj⟩
    · rw [hj, Fin.snoc_last _ _, Fin.snoc_last _ _]
    · rw [hj, Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _]
  simp only [prefixKraus]
  have hA' : (fun j => (Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA × Fin cardB) v o j).1) =
      Fin.snoc (fun j => (v j).1) o.1 := funext hA
  have hB' : (fun j => (Fin.snoc (α := fun _ : Fin (i + 1) => Fin cardA × Fin cardB) v o j).2) =
      Fin.snoc (fun j => (v j).2) o.2 := funext hB
  rw [hA', hB', prefixOp_snoc KA _ _ hi, prefixOp_snoc KB _ _ hi]
  have hkron := kronecker_wireProd_singleton (⟨i, by omega⟩ : Fin (k + m)) (KA o.1) (KB o.2)
  simp only [Matrix.kronecker] at hkron ⊢
  rw [Matrix.mul_kronecker_mul, hkron]

/-! ### The one-step trace formula -/

private theorem trace_pairWireOp_sandwich {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {n : ℕ} (i : Fin n) (h : 0 < n) (K : CMatrix (Prod a b))
    (P Y : CMatrix (FunPair a b n)) :
    ((pairWireOp i K * P) * Y * (pairWireOp i K * P)ᴴ).trace =
      ((P * Y * Pᴴ) * pairWireOp i (Kᴴ * K)).trace := by
  rw [Matrix.conjTranspose_mul, pairWireOp_conjTranspose i h]
  rw [show pairWireOp i K * P * Y * (Pᴴ * pairWireOp i Kᴴ) =
      pairWireOp i K * (P * Y * Pᴴ) * (pairWireOp i K)ᴴ by
    rw [pairWireOp_conjTranspose i h]
    simp only [Matrix.mul_assoc]]
  rw [trace_mul_mul_conjTranspose, pairWireOp_conjTranspose i h, pairWireOp_mul i h]

private theorem mass_snoc_eq_trace_pairWireOp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (τ' : State (FunPair a b (k + m))) (i : ℕ) (hi : i < k) (v : Fin i → Fin S.score.card)
    (o : Fin S.cardA × Fin S.cardB) :
    SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re)
        (Nat.succ_le_of_lt hi) (Fin.snoc v (S.equiv o)) =
      ((prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
          (fun j => S.equiv.symm (v j)) * τ'.matrix *
        (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
          (fun j => S.equiv.symm (v j)))ᴴ) *
        pairWireOp (⟨i, by omega⟩ : Fin (k + m))
          (Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2))).trace.re := by
  rw [mass_eq_trace_prefix S k m τ' (i + 1) (Nat.succ_le_of_lt hi)]
  have hsnoc : (fun j => S.equiv.symm
        (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v (S.equiv o) j)) =
      Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.cardA × Fin S.cardB)
        (fun j => S.equiv.symm (v j)) o := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp
  rw [hsnoc, prefixKraus_snoc _ _ _ _ hi]
  rw [trace_pairWireOp_sandwich (⟨i, by omega⟩ : Fin (k + m)) (by omega)]
  have hkron : (Matrix.kronecker (krausOfPOVM S.povmA o.1) (krausOfPOVM S.povmB o.2))ᴴ *
      Matrix.kronecker (krausOfPOVM S.povmA o.1) (krausOfPOVM S.povmB o.2) =
        Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2) := by
    simp only [Matrix.kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
      krausOfPOVM_conjTranspose_mul_self]
  rw [hkron]

/-- The conditional mean at a positive-mass prefix is the product-measurement
law of the one-pair marginal of the prefix state. -/
theorem condMean_eq_marginal_law {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (τ' : State (FunPair a b (k + m))) (i : ℕ) (hi : i < k) (v : Fin i → Fin S.score.card)
    (h : SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re) hi.le v ≠ 0) :
    SequentialTest.condMean k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re)
        (fun _ v => S.score.score (v (Fin.last _))) 0 hi v =
      (∑ o : Fin S.cardA × Fin S.cardB,
        (pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega)
            (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
                (fun j => S.equiv.symm (v j)) * τ'.matrix *
              (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
                (fun j => S.equiv.symm (v j)))ᴴ) *
          Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re *
            S.score.score (S.equiv o)) /
        (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
            (fun j => S.equiv.symm (v j)) * τ'.matrix *
          (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
            (fun j => S.equiv.symm (v j)))ᴴ).trace.re := by
  simp only [SequentialTest.condMean, ite_eq_right h]
  rw [mass_eq_trace_prefix S k m τ' i hi.le v]
  apply congrArg (fun z : ℝ => z / _)
  calc
    (∑ x : Fin S.score.card,
        SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re)
            (Nat.succ_le_of_lt hi)
            (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v x) *
          S.score.score
            (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v x (Fin.last i))) =
        ∑ o : Fin S.cardA × Fin S.cardB,
          SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re)
              (Nat.succ_le_of_lt hi)
              (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v (S.equiv o)) *
            S.score.score
              (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v (S.equiv o) (Fin.last i)) :=
      (Equiv.sum_comp S.equiv (fun x : Fin S.score.card =>
        SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re)
            (Nat.succ_le_of_lt hi)
            (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v x) *
          S.score.score
            (Fin.snoc (α := fun _ : Fin (i + 1) => Fin S.score.card) v x (Fin.last i)))).symm
    _ = _ := by
      refine Finset.sum_congr (M := ℝ) rfl fun o _ => ?_
      rw [mass_snoc_eq_trace_pairWireOp S k m τ' i hi v o, Fin.snoc_last,
        trace_mul_pairWireOp (⟨i, by omega⟩ : Fin (k + m)) (by omega)]

/-- The sequential score of a record is the sum of its one-pair scores. -/
theorem score_eq_sum {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k : ℕ)
    (u : Fin k → Fin S.score.card) :
    SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u =
      ∑ i : Fin k, S.score.score (u i) := by
  rfl

private theorem weighted_law_le_of_subSeparable {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ)
    {Y : CMatrix (Prod a b)} (hY : SubSeparable Y) :
    (∑ o : Fin S.cardA × Fin S.cardB,
      (Y * Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re *
        S.score.score (S.equiv o)) ≤ (S.score.mean - S.score.gap) * Y.trace.re := by
  rcases hY with ⟨c, σ, hσ, rfl⟩
  have hσ1 : σ.reindex (pairOneEquiv a b) ∈ separableSet a b 1 := by
    exact isSeparable_reindex_prodCongr' hσ _ _
  have hs := S.hsep _ hσ1
  have hround : (σ.reindex (pairOneEquiv a b)).reindex (pairOneEquiv a b).symm = σ := by
    apply State.ext
    ext x y
    simp [State.reindex_matrix]
  rw [hround] at hs
  simp only [localLaw] at hs
  have hc := mul_le_mul_of_nonneg_left hs (NNReal.coe_nonneg c)
  calc
    (∑ o : Fin S.cardA × Fin S.cardB,
        (((c : ℝ) • σ.matrix) *
          Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re *
            S.score.score (S.equiv o)) =
        (c : ℝ) * ∑ o : Fin S.cardA × Fin S.cardB,
          (σ.matrix * Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re *
            S.score.score (S.equiv o) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      ring
    _ ≤ (c : ℝ) * (S.score.mean - S.score.gap) := hc
    _ = (S.score.mean - S.score.gap) * (((c : ℝ) • σ.matrix).trace.re) := by
      rw [Matrix.trace_smul, σ.trace_eq_one, Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one]
      ring

/-- Piani's conditional estimate: on a separable input, every positive-mass
prefix has conditional mean at most `mean - gap`. -/
theorem condMean_le_of_separable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    {τ : State (Pair a b (m + k))} (hτ : τ ∈ separableSet a b (m + k))
    (i : ℕ) (hi : i < k) (v : Fin i → Fin S.score.card)
    (h : SequentialTest.mass k
      (fun u => ((testFun S k m).branch u
        (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix).trace.re) hi.le v ≠ 0) :
    SequentialTest.condMean k
      (fun u => ((testFun S k m).branch u
        (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix).trace.re)
      (fun _ v => S.score.score (v (Fin.last _))) 0 hi v ≤ S.score.mean - S.score.gap := by
  have : Nonempty a := ρ.nonempty.map Prod.fst
  have : Nonempty b := ρ.nonempty.map Prod.snd
  rw [condMean_eq_marginal_law S k m (τ.reindex (pairTestedFirstEquiv a b k m).symm) i hi v h]
  set Y : CMatrix (FunPair a b (k + m)) :=
    prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
        (fun j => S.equiv.symm (v j)) *
      (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix *
      (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
        (fun j => S.equiv.symm (v j)))ᴴ with hYdef
  have hY : SubSeparable Y := by
    rw [hYdef]
    exact subSeparable_kron_sandwich
      (prefixOp (k := k) (m := m) (krausOfPOVM S.povmA)
        (fun j => (S.equiv.symm (v j)).1))
      (prefixOp (k := k) (m := m) (krausOfPOVM S.povmB)
        (fun j => (S.equiv.symm (v j)).2))
      (subSeparable_reindex_pairTestedFirst hτ)
  have hnum := weighted_law_le_of_subSeparable S
    (subSeparable_pairWireMarginal (⟨i, by omega⟩ : Fin (k + m)) (by omega) hY)
  have h' := h
  rw [mass_eq_trace_prefix S k m (τ.reindex (pairTestedFirstEquiv a b k m).symm) i hi.le v] at h'
  have hne : Y.trace.re ≠ 0 := by simpa only [hYdef] using h'
  have hpos : 0 < Y.trace.re :=
    lt_of_le_of_ne (subSeparable_trace_nonneg hY) (Ne.symm hne)
  rw [div_le_iff₀ hpos]
  have htrace : (pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) Y).trace =
      Y.trace := by
    rw [pairWireMarginal_eq, QIT.partialTraceB_trace, WireFam.matReindex_trace]
  rw [htrace] at hnum
  exact hnum

/-! ### IID product states in the function model -/

private theorem tensorPower_matrix_eq_tensorPowMatrix' {a : Type} [Fintype a] [DecidableEq a]
    (ρ : State a) (n : ℕ) :
    (ρ.tensorPower n).matrix = TensorPower.tensorPowMatrix ρ.matrix n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.kronecker ρ.matrix (ρ.tensorPower n).matrix =
        Matrix.kronecker ρ.matrix (TensorPower.tensorPowMatrix ρ.matrix n)
      rw [ih]

private theorem tensorPowerBipartite_reindex_pairFun_apply {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ)
    (x y : FunPair a b n) :
    ((ρ.tensorPowerBipartite n).reindex (pairFunEquiv a b n).symm).matrix x y =
      ∏ j : Fin n, ρ.matrix (x.1 j, x.2 j) (y.1 j, y.2 j) := by
  rw [State.reindex_matrix, State.tensorPowerBipartite_matrix,
    tensorPower_matrix_eq_tensorPowMatrix']
  have h := congrFun (congrFun
    (TensorPower.matReindex_tensorPowerProdEquiv_tensorPowMatrix ρ.matrix n) x) y
  rw [TensorPower.tensorPowMatrixPair_apply, WireFam.matReindex_apply, WireFam.matReindex_apply] at h
  exact h

private theorem tensorPowerBipartite_reindex_pairTestedFirst_apply {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (k m : ℕ)
    (x y : FunPair a b (k + m)) :
    ((ρ.tensorPowerBipartite (m + k)).reindex
      (pairTestedFirstEquiv a b k m).symm).matrix x y =
        ∏ j : Fin (k + m), ρ.matrix (x.1 j, x.2 j) (y.1 j, y.2 j) := by
  let e : FunPair a b (k + m) ≃ FunPair a b (m + k) :=
    ((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl a)).prodCongr
      ((finCongr (Nat.add_comm k m)).arrowCongr (Equiv.refl b))
  have hstate : (ρ.tensorPowerBipartite (m + k)).reindex
      (pairTestedFirstEquiv a b k m).symm =
      ((ρ.tensorPowerBipartite (m + k)).reindex
        (pairFunEquiv a b (m + k)).symm).reindex e.symm := by
    apply State.ext
    ext z z'
    rfl
  rw [hstate, State.reindex_matrix]
  change ((ρ.tensorPowerBipartite (m + k)).reindex
    (pairFunEquiv a b (m + k)).symm).matrix (e x) (e y) = _
  rw [tensorPowerBipartite_reindex_pairFun_apply]
  simpa [e, Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Function.comp_def] using
    (Equiv.prod_comp (finCongr (Nat.add_comm k m)).symm
      (fun j : Fin (k + m) => ρ.matrix (x.1 j, x.2 j) (y.1 j, y.2 j)))

/-- A Kraus operator that acts on the first component of a split register and
then discards that component sends a split product matrix to a scalar multiple
of the second factor. -/
private theorem sandwich_eq_smul_of_split {T R Z : Type} [Fintype T] [DecidableEq T]
    [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] (e : T × R ≃ Z)
    (A : Matrix R Z ℂ) (D : T → ℂ) (XT : CMatrix T) (X : CMatrix Z) (XR : CMatrix R)
    (hA : ∀ r z, A r z = D (e.symm z).1 * (if (e.symm z).2 = r then (1 : ℂ) else 0))
    (hX : ∀ z z', X z z' = XT (e.symm z).1 (e.symm z').1 * XR (e.symm z).2 (e.symm z').2) :
    A * X * Aᴴ =
      (∑ t : T, ∑ t' : T, D t * XT t t' * star (D t')) • XR := by
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  let E : (T × T) × (R × R) ≃ Z × Z :=
    (Equiv.prodProdProdComm T T R R).trans (e.prodCongr e)
  symm
  conv_rhs => simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => rw [← Fintype.sum_prod_type
    (fun p : Z × Z => A r p.1 * X p.1 p.2 * star (A r' p.2))]
  conv_rhs => rw [← Equiv.sum_comp E (fun p : Z × Z => A r p.1 * X p.1 p.2 * star (A r' p.2))]
  have hstar (p : Prop) [Decidable p] :
      star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
    split_ifs <;> simp
  simp only [E, Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, hA, hX, Equiv.symm_apply_apply, star_mul, hstar]
  symm
  have hterm (x : (T × T) × (R × R)) :
      (D x.1.1 * if x.2.1 = r then (1 : ℂ) else 0) *
          (XT x.1.1 x.1.2 * XR x.2.1 x.2.2) *
        ((if x.2.2 = r' then 1 else 0) * star (D x.1.2)) =
      (D x.1.1 * XT x.1.1 x.1.2 * star (D x.1.2)) *
        ((if x.2.1 = r then (1 : ℂ) else 0) * XR x.2.1 x.2.2 *
          (if x.2.2 = r' then 1 else 0)) := by
    ring
  simp_rw [hterm]
  have hR : (∑ s : R × R, (if s.1 = r then (1 : ℂ) else 0) * XR s.1 s.2 *
      (if s.2 = r' then 1 else 0)) = XR r r' := by
    rw [Fintype.sum_prod_type]
    simp
  have hfactor :
      (∑ x : (T × T) × (R × R),
        (D x.1.1 * XT x.1.1 x.1.2 * star (D x.1.2)) *
          ((if x.2.1 = r then (1 : ℂ) else 0) * XR x.2.1 x.2.2 *
            (if x.2.2 = r' then 1 else 0))) =
        (∑ t : T, ∑ t' : T, D t * XT t t' * star (D t')) *
          (∑ s : R × R, (if s.1 = r then (1 : ℂ) else 0) * XR s.1 s.2 *
            (if s.2 = r' then 1 else 0)) := by
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum Finset.univ Finset.univ
      (fun p : T × T => D p.1 * XT p.1 p.2 * star (D p.2))
      (fun s : R × R => (if s.1 = r then (1 : ℂ) else 0) * XR s.1 s.2 *
        (if s.2 = r' then 1 else 0))]
    rw [Fintype.sum_prod_type]
  rw [hfactor, hR]

private def funPairAppendEquiv (a b : Type) (k m : ℕ) :
    FunPair a b k × FunPair a b m ≃ FunPair a b (k + m) where
  toFun p := (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2)
  invFun x := ((preWires x.1, preWires x.2), (sufWires x.1, sufWires x.2))
  left_inv p := by
    rcases p with ⟨⟨xTA, xTB⟩, ⟨xRA, xRB⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · funext j
        exact Fin.append_left xTA xRA j
      · funext j
        exact Fin.append_left xTB xRB j
    · apply Prod.ext
      · funext j
        exact Fin.append_right xTA xRA j
      · funext j
        exact Fin.append_right xTB xRB j
  right_inv x := by
    rcases x with ⟨xA, xB⟩
    apply Prod.ext
    · funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · show Fin.append (preWires xA) (sufWires xA) (Fin.castAdd m i) = xA (Fin.castAdd m i)
        rw [Fin.append_left]
        rfl
      · show Fin.append (preWires xA) (sufWires xA) (Fin.natAdd k i) = xA (Fin.natAdd k i)
        rw [Fin.append_right]
        rfl
    · funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · show Fin.append (preWires xB) (sufWires xB) (Fin.castAdd m i) = xB (Fin.castAdd m i)
        rw [Fin.append_left]
        rfl
      · show Fin.append (preWires xB) (sufWires xB) (Fin.natAdd k i) = xB (Fin.natAdd k i)
        rw [Fin.append_right]
        rfl

private theorem tensorPowerBipartite_testedFirst_append {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (k m : ℕ)
    (xT yT : FunPair a b k) (xR yR : FunPair a b m) :
    ((ρ.tensorPowerBipartite (m + k)).reindex
        (pairTestedFirstEquiv a b k m).symm).matrix
      (funPairAppendEquiv a b k m (xT, xR)) (funPairAppendEquiv a b k m (yT, yR)) =
    ((ρ.tensorPowerBipartite k).reindex (pairFunEquiv a b k).symm).matrix xT yT *
      ((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix xR yR := by
  rw [tensorPowerBipartite_reindex_pairTestedFirst_apply,
    tensorPowerBipartite_reindex_pairFun_apply, tensorPowerBipartite_reindex_pairFun_apply]
  change (∏ j : Fin (k + m), ρ.matrix
    ((Fin.append xT.1 xR.1 j, Fin.append xT.2 xR.2 j))
    ((Fin.append yT.1 yR.1 j, Fin.append yT.2 yR.2 j))) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem wireKraus_append_apply {a : Type} [Fintype a] [DecidableEq a]
    {cardA k m : ℕ} (KA : Fin cardA → CMatrix a) (u : Fin k → Fin cardA)
    (q : Fin k → a) (r xR : Fin m → a) (xT : Fin k → a) :
    wireKraus KA u q r (Fin.append xT xR) =
      (∏ j : Fin k, KA (u j) (q j) (xT j)) * (if xR = r then (1 : ℂ) else 0) := by
  simp only [wireKraus, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.append q r)]
  · simp only [embedFirst, ite_true, one_mul]
    rw [recordOp, wireProd_apply, Fin.prod_univ_add]
    have hfirst :
        (∏ j : Fin k,
          (if (Fin.castAdd m j) ∈ testedWires k (k + m) then
            (if h : (Fin.castAdd m j).val < k then KA (u ⟨(Fin.castAdd m j).val, h⟩) else 1)
              ((Fin.append q r) (Fin.castAdd m j)) ((Fin.append xT xR) (Fin.castAdd m j))
          else if (Fin.append q r) (Fin.castAdd m j) = (Fin.append xT xR) (Fin.castAdd m j) then
            (1 : ℂ) else 0)) = ∏ j : Fin k, KA (u j) (q j) (xT j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [testedWires]
    have hsecond :
        (∏ j : Fin m,
          (if (Fin.natAdd k j) ∈ testedWires k (k + m) then
            (if h : (Fin.natAdd k j).val < k then KA (u ⟨(Fin.natAdd k j).val, h⟩) else 1)
              ((Fin.append q r) (Fin.natAdd k j)) ((Fin.append xT xR) (Fin.natAdd k j))
          else if (Fin.append q r) (Fin.natAdd k j) = (Fin.append xT xR) (Fin.natAdd k j) then
            (1 : ℂ) else 0)) = if xR = r then (1 : ℂ) else 0 := by
      have hterm : ∀ j : Fin m,
          (if (Fin.natAdd k j) ∈ testedWires k (k + m) then
            (if h : (Fin.natAdd k j).val < k then KA (u ⟨(Fin.natAdd k j).val, h⟩) else 1)
              ((Fin.append q r) (Fin.natAdd k j)) ((Fin.append xT xR) (Fin.natAdd k j))
          else if (Fin.append q r) (Fin.natAdd k j) = (Fin.append xT xR) (Fin.natAdd k j) then
            (1 : ℂ) else 0) = if xR j = r j then (1 : ℂ) else 0 := by
        intro j
        have hj : ¬ (Fin.natAdd k j : Fin (k + m)).val < k := by
          simp only [Fin.val_natAdd]
          omega
        simp [testedWires, eq_comm]
      rw [Finset.prod_congr rfl (fun j _ => hterm j)]
      exact prod_ite_eq' xR r
    rw [hfirst, hsecond]
  · intro z _ hz
    simp [embedFirst, hz]
  · intro hz
    exact absurd (Finset.mem_univ (Fin.append q r)) hz

/-! ### The product factorization of the branch -/

/-- Complex scalar multiplication on matrices is real scalar multiplication of the
real part. -/
private theorem complex_smul_eq_real_smul {X : Type} [Fintype X] [DecidableEq X]
    (r : ℝ) (M : CMatrix X) : (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

/-- Entry formula of the two-laboratory Kraus operator on an appended input. -/
private theorem wireKraus_kronecker_append_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {cardA cardB k m : ℕ}
    (KA : Fin cardA → CMatrix a) (KB : Fin cardB → CMatrix b)
    (uA : Fin k → Fin cardA) (uB : Fin k → Fin cardB)
    (qA : Fin k → a) (qB : Fin k → b)
    (r : FunPair a b m) (xT : FunPair a b k) (xR : FunPair a b m) :
    Matrix.kronecker (wireKraus (m := m) KA uA qA) (wireKraus (m := m) KB uB qB)
        r (funPairAppendEquiv a b k m (xT, xR)) =
      ((∏ j : Fin k, KA (uA j) (qA j) (xT.1 j)) *
          (∏ j : Fin k, KB (uB j) (qB j) (xT.2 j))) *
        (if xR = r then (1 : ℂ) else 0) := by
  have h1 := wireKraus_append_apply (m := m) KA uA qA r.1 xR.1 xT.1
  have h2 := wireKraus_append_apply (m := m) KB uB qB r.2 xR.2 xT.2
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
  change wireKraus (m := m) KA uA qA r.1 (Fin.append xT.1 xR.1) *
      wireKraus (m := m) KB uB qB r.2 (Fin.append xT.2 xR.2) = _
  rw [h1, h2]
  have hpair : (if xR.1 = r.1 then (1 : ℂ) else 0) * (if xR.2 = r.2 then 1 else 0) =
      if xR = r then 1 else 0 := by
    by_cases hA : xR.1 = r.1 <;> by_cases hB : xR.2 = r.2
    · have h : xR = r := Prod.ext hA hB
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left h]; norm_num
    · have h : xR ≠ r := fun hh => hB (congrArg Prod.snd hh)
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right h]; norm_num
    · have h : xR ≠ r := fun hh => hA (congrArg Prod.fst hh)
      rw [ite_eq_right hA, ite_eq_right h]; norm_num
    · have h : xR ≠ r := fun hh => hA (congrArg Prod.fst hh)
      rw [ite_eq_right hA, ite_eq_right h]; norm_num
  rw [show ((∏ j : Fin k, KA (uA j) (qA j) (xT.1 j)) *
        (if xR.1 = r.1 then (1 : ℂ) else 0)) *
      ((∏ j : Fin k, KB (uB j) (qB j) (xT.2 j)) *
        (if xR.2 = r.2 then (1 : ℂ) else 0)) =
      ((∏ j : Fin k, KA (uA j) (qA j) (xT.1 j)) *
        (∏ j : Fin k, KB (uB j) (qB j) (xT.2 j))) *
        ((if xR.1 = r.1 then (1 : ℂ) else 0) *
          (if xR.2 = r.2 then (1 : ℂ) else 0)) by ring, hpair]

/-- **The product factorization of the branch**: the branch of `testFun` on the
tested-first IID product state is a real scalar multiple of the suffix IID
product state, with scalar its own trace. -/
theorem branch_product {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix) =
      (((testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re) •
        (((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix) := by
  let τ : State (FunPair a b (k + m)) :=
    (ρ.tensorPowerBipartite (m + k)).reindex (pairTestedFirstEquiv a b k m).symm
  let XT : CMatrix (FunPair a b k) :=
    ((ρ.tensorPowerBipartite k).reindex (pairFunEquiv a b k).symm).matrix
  let XR : CMatrix (FunPair a b m) :=
    ((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix
  let uA : Fin k → Fin S.cardA := ((recordEquiv S k).symm u).1
  let uB : Fin k → Fin S.cardB := ((recordEquiv S k).symm u).2
  change (testFun S k m).branch u τ.matrix = _ • XR
  rw [testFun_branch_eq_ofKraus]
  let Kfun : (Fin k → a) × (Fin k → b) → Matrix (FunPair a b m) (FunPair a b (k + m)) ℂ :=
    fun p => Matrix.kronecker (wireKraus (m := m) (krausOfPOVM S.povmA) uA p.1)
      (wireKraus (m := m) (krausOfPOVM S.povmB) uB p.2)
  change MatrixMap.ofKraus Kfun τ.matrix = _ • XR
  have hbranch_eq : (testFun S k m).branch u τ.matrix = MatrixMap.ofKraus Kfun τ.matrix := by
    rw [testFun_branch_eq_ofKraus]
  let Dfun : (Fin k → a) × (Fin k → b) → FunPair a b k → ℂ := fun p t =>
    (∏ j : Fin k, krausOfPOVM S.povmA (uA j) (p.1 j) (t.1 j)) *
      (∏ j : Fin k, krausOfPOVM S.povmB (uB j) (p.2 j) (t.2 j))
  have hfac : ∀ p : (Fin k → a) × (Fin k → b),
      Kfun p * τ.matrix * (Kfun p)ᴴ =
        (∑ t : FunPair a b k, ∑ t' : FunPair a b k,
          Dfun p t * XT t t' * star (Dfun p t')) • XR := by
    intro p
    refine sandwich_eq_smul_of_split (funPairAppendEquiv a b k m) (Kfun p) (Dfun p)
      XT τ.matrix XR ?_ ?_
    · intro r z
      let xT : FunPair a b k := ((funPairAppendEquiv a b k m).symm z).1
      let xR : FunPair a b m := ((funPairAppendEquiv a b k m).symm z).2
      have hz : z = funPairAppendEquiv a b k m (xT, xR) := by
        simp [xT, xR]
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      rw [show (funPairAppendEquiv a b k m).symm
          ((funPairAppendEquiv a b k m) (xT, xR)) = (xT, xR) from
        Equiv.symm_apply_apply (funPairAppendEquiv a b k m) (xT, xR)]
      simpa [Kfun, Dfun] using
        (wireKraus_kronecker_append_apply (m := m) (krausOfPOVM S.povmA)
          (krausOfPOVM S.povmB) uA uB p.1 p.2 r xT xR)
    · intro z z'
      let e := funPairAppendEquiv a b k m
      have h := tensorPowerBipartite_testedFirst_append ρ k m
        (e.symm z).1 (e.symm z').1 (e.symm z).2 (e.symm z').2
      calc τ.matrix z z'
          = τ.matrix (e (e.symm z)) (e (e.symm z')) := by
              rw [e.apply_symm_apply z, e.apply_symm_apply z']
        _ = XT (e.symm z).1 (e.symm z').1 * XR (e.symm z).2 (e.symm z').2 := by
              simpa [τ, XT, XR, e] using h
  have hbranch : MatrixMap.ofKraus Kfun τ.matrix =
      (∑ p : (Fin k → a) × (Fin k → b),
        ∑ t : FunPair a b k, ∑ t' : FunPair a b k,
          Dfun p t * XT t t' * star (Dfun p t')) • XR := by
    simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => hfac p
  have hXRtrace : XR.trace = 1 := by
    change ((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix.trace = 1
    exact ((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).trace_eq_one
  have hPSD0 : ((testFun S k m).branch u τ.matrix).PosSemidef :=
    ((testFun S k m).branchTraceNonincreasingCP u).mapsPositive τ.matrix τ.pos
  have hPSD : (MatrixMap.ofKraus Kfun τ.matrix).PosSemidef := hbranch_eq ▸ hPSD0
  have htrace_eq : (MatrixMap.ofKraus Kfun τ.matrix).trace =
      (∑ p : (Fin k → a) × (Fin k → b),
        ∑ t : FunPair a b k, ∑ t' : FunPair a b k,
          Dfun p t * XT t t' * star (Dfun p t')) := by
    rw [hbranch, Matrix.trace_smul, hXRtrace]
    simp
  have htrace_re : (∑ p : (Fin k → a) × (Fin k → b),
        ∑ t : FunPair a b k, ∑ t' : FunPair a b k,
          Dfun p t * XT t t' * star (Dfun p t')) =
      (((MatrixMap.ofKraus Kfun τ.matrix).trace.re : ℂ)) := by
    rw [← htrace_eq]
    apply Complex.ext
    · simp
    · simpa using (Matrix.PosSemidef.trace_nonneg hPSD).2.symm
  change MatrixMap.ofKraus Kfun τ.matrix =
    (((MatrixMap.ofKraus Kfun τ.matrix).trace.re) • XR)
  calc MatrixMap.ofKraus Kfun τ.matrix
      = (∑ p : (Fin k → a) × (Fin k → b),
          ∑ t : FunPair a b k, ∑ t' : FunPair a b k,
            Dfun p t * XT t t' * star (Dfun p t')) • XR := hbranch
    _ = (((MatrixMap.ofKraus Kfun τ.matrix).trace.re : ℂ)) • XR := by rw [htrace_re]
    _ = (((MatrixMap.ofKraus Kfun τ.matrix).trace.re)) • XR :=
        complex_smul_eq_real_smul _ _
open scoped Kronecker

private theorem prefixOp_apply {α : Type} [Fintype α] [DecidableEq α] {cardA k m i : ℕ}
    (KA : Fin cardA → CMatrix α) (v : Fin i → Fin cardA)
    (x y : Fin (k + m) → α) :
    prefixOp (k := k) (m := m) KA v x y =
      ∏ j : Fin (k + m),
        (if h : j.val < i then KA (v ⟨j.val, h⟩) (x j) (y j)
         else if x j = y j then (1 : ℂ) else 0) := by
  rw [prefixOp, wireProd_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < i
  · have hmem : j ∈ testedWires i (k + m) := by simp [testedWires, hj]
    rw [ite_eq_left hmem, dite_eq_left hj, dite_eq_left hj]
  · have hmem : j ∉ testedWires i (k + m) := by simp [testedWires, hj]
    rw [ite_eq_right hmem, dite_eq_right hj]

private theorem matReindex_wireSplit_prefixOp {α : Type} [Fintype α] [DecidableEq α]
    {cardA k m i : ℕ} (KA : Fin cardA → CMatrix α) (v : Fin i → Fin cardA) (hi : i < k) :
    WireFam.matReindex (wireSplit α (⟨i, by omega⟩ : Fin (k + m)) (by omega))
        (prefixOp (k := k) (m := m) KA v) =
      Matrix.kronecker (1 : CMatrix α)
        (wireProd (testedWires i (k + m - 1))
          (fun j => if h : j.val < i then KA (v ⟨j.val, h⟩) else 1)) := by
  ext ⟨u, r⟩ ⟨u', r'⟩
  rw [WireFam.matReindex_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, prefixOp_apply, wireProd_apply]
  set x : Fin (k + m) → α := (wireSplit α (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (u, r) with hx
  set y : Fin (k + m) → α := (wireSplit α (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (u', r') with hy
  rw [← Equiv.prod_comp (finCongr (by omega : k + m - 1 + 1 = k + m))
    (fun j : Fin (k + m) =>
      if h : j.val < i then KA (v ⟨j.val, h⟩) (x j) (y j)
      else if x j = y j then (1 : ℂ) else 0)]
  show (∏ j : Fin (k + m - 1 + 1),
      if h : (Fin.cast (by omega : k + m - 1 + 1 = k + m) j).val < i then
        KA (v ⟨(Fin.cast (by omega : k + m - 1 + 1 = k + m) j).val, h⟩)
          (x (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
          (y (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
      else if x (Fin.cast (by omega : k + m - 1 + 1 = k + m) j) =
          y (Fin.cast (by omega : k + m - 1 + 1 = k + m) j) then (1 : ℂ) else 0) = _
  rw [Fin.prod_univ_succAbove (fun j : Fin (k + m - 1 + 1) =>
      if h : (Fin.cast (by omega : k + m - 1 + 1 = k + m) j).val < i then
        KA (v ⟨(Fin.cast (by omega : k + m - 1 + 1 = k + m) j).val, h⟩)
          (x (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
          (y (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
      else if x (Fin.cast (by omega : k + m - 1 + 1 = k + m) j) =
          y (Fin.cast (by omega : k + m - 1 + 1 = k + m) j) then (1 : ℂ) else 0)
    (⟨i, by omega⟩ : Fin (k + m - 1 + 1))]
  have hpivot :
      (if h : (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            (⟨i, by omega⟩ : Fin (k + m - 1 + 1))).val < i then
          KA (v ⟨(Fin.cast (by omega : k + m - 1 + 1 = k + m)
              (⟨i, by omega⟩ : Fin (k + m - 1 + 1))).val, h⟩)
            (x (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              (⟨i, by omega⟩ : Fin (k + m - 1 + 1))))
            (y (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              (⟨i, by omega⟩ : Fin (k + m - 1 + 1))))
        else if x (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              (⟨i, by omega⟩ : Fin (k + m - 1 + 1))) =
            y (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              (⟨i, by omega⟩ : Fin (k + m - 1 + 1))) then (1 : ℂ) else 0) =
      (if u = u' then (1 : ℂ) else 0) := by
    have hidx : Fin.cast (by omega : k + m - 1 + 1 = k + m)
        (⟨i, by omega⟩ : Fin (k + m - 1 + 1)) = (⟨i, by omega⟩ : Fin (k + m)) := Fin.ext rfl
    have hnot : ¬ (Fin.cast (by omega : k + m - 1 + 1 = k + m)
        (⟨i, by omega⟩ : Fin (k + m - 1 + 1))).val < i := by simp
    rw [dite_eq_right hnot, hidx]
    have hxself : x (⟨i, by omega⟩ : Fin (k + m)) = u := by
      rw [hx]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) u r
    have hyself : y (⟨i, by omega⟩ : Fin (k + m)) = u' := by
      rw [hy]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) u' r'
    rw [hxself, hyself]
  have hterm : ∀ j' : Fin (k + m - 1),
      (if h : (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')).val < i then
          KA (v ⟨(Fin.cast (by omega : k + m - 1 + 1 = k + m)
              ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')).val, h⟩)
            (x (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')))
            (y (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')))
        else if x (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) =
            y (Fin.cast (by omega : k + m - 1 + 1 = k + m)
              ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) then (1 : ℂ) else 0) =
      (if h : j'.val < i then KA (v ⟨j'.val, h⟩) (r j') (r' j')
       else if r j' = r' j' then (1 : ℂ) else 0) := by
    intro j'
    let jc : Fin (k + m) := Fin.cast (by omega : k + m - 1 + 1 = k + m)
      ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')
    have hxr : x jc = r j' := by
      rw [hx]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) u r j'
    have hyr : y jc = r' j' := by
      rw [hy]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) u' r' j'
    change (if h : jc.val < i then KA (v ⟨jc.val, h⟩) (x jc) (y jc)
      else if x jc = y jc then (1 : ℂ) else 0) = _
    by_cases hji : j'.val < i
    · have hlt : (Fin.castSucc j' : Fin (k + m - 1 + 1)) <
          (⟨i, by omega⟩ : Fin (k + m - 1 + 1)) := by
        simp [Fin.lt_def, hji]
      have hs : (⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j' = Fin.castSucc j' :=
        Fin.succAbove_of_castSucc_lt _ _ hlt
      have hjc : jc.val = j'.val := by
        simp [jc, hs]
      have hcond : jc.val < i := by omega
      rw [dite_eq_left hcond, dite_eq_left hji]
      have hidx : (⟨jc.val, hcond⟩ : Fin i) = ⟨j'.val, hji⟩ := Fin.ext hjc
      rw [hidx, hxr, hyr]
    · have hle : (⟨i, by omega⟩ : Fin (k + m - 1 + 1)) ≤ Fin.castSucc j' := by
        simp [Fin.le_def]
        omega
      have hs : (⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j' = Fin.succ j' :=
        Fin.succAbove_of_le_castSucc _ _ hle
      have hjc : jc.val = j'.val + 1 := by
        simp [jc, hs]
      have hcond : ¬ jc.val < i := by omega
      rw [dite_eq_right hcond, dite_eq_right hji, hxr, hyr]
  rw [hpivot]
  have hRHSterm : ∀ j' : Fin (k + m - 1),
      (if j' ∈ testedWires i (k + m - 1) then
          (if h : j'.val < i then KA (v ⟨j'.val, h⟩) else 1) ((u, r).2 j') ((u', r').2 j')
        else if (u, r).2 j' = (u', r').2 j' then (1 : ℂ) else 0) =
      (if h : j'.val < i then KA (v ⟨j'.val, h⟩) (r j') (r' j')
       else if r j' = r' j' then (1 : ℂ) else 0) := by
    intro j'
    by_cases hji : j'.val < i
    · have hmem : j' ∈ testedWires i (k + m - 1) := by simp [testedWires, hji]
      rw [ite_eq_left hmem, dite_eq_left hji, dite_eq_left hji]
    · have hmem : j' ∉ testedWires i (k + m - 1) := by simp [testedWires, hji]
      rw [ite_eq_right hmem, dite_eq_right hji]
  rw [Finset.prod_congr rfl (fun j' _ => hterm j')]
  rw [Finset.prod_congr rfl (fun j' _ => hRHSterm j')]



private theorem matReindex_regroup_kron {α γ β δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (A : CMatrix α) (C : CMatrix γ) (B : CMatrix β) (D : CMatrix δ) :
    WireFam.matReindex (regroupEquiv α γ β δ)
        (Matrix.kronecker (Matrix.kronecker A C) (Matrix.kronecker B D)) =
      Matrix.kronecker (Matrix.kronecker A B) (Matrix.kronecker C D) := by
  have hsymm : ∀ (p : Prod (Prod α β) (Prod γ δ)),
      (regroupEquiv α γ β δ).symm p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by
    rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    rfl
  ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩
  simp only [WireFam.matReindex_apply, hsymm, Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring

private theorem matReindex_split_prefixKraus {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {cardA cardB k m i : ℕ}
    (KA : Fin cardA → CMatrix a) (KB : Fin cardB → CMatrix b)
    (v : Fin i → Fin cardA × Fin cardB) (hi : i < k) :
    WireFam.matReindex (splitEquiv a b (⟨i, by omega⟩ : Fin (k + m)) (by omega))
        (prefixKraus (k := k) (m := m) KA KB v) =
      Matrix.kronecker (1 : CMatrix (Prod a b))
        (Matrix.kronecker
          (wireProd (testedWires i (k + m - 1))
            (fun j => if h : j.val < i then KA (v ⟨j.val, h⟩).1 else 1))
          (wireProd (testedWires i (k + m - 1))
            (fun j => if h : j.val < i then KB (v ⟨j.val, h⟩).2 else 1))) := by
  have htrans : splitEquiv a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) =
      ((wireSplit a (⟨i, by omega⟩ : Fin (k + m)) (by omega)).prodCongr
        (wireSplit b (⟨i, by omega⟩ : Fin (k + m)) (by omega))).trans
        (regroupEquiv a (Fin (k + m - 1) → a) b (Fin (k + m - 1) → b)) := rfl
  rw [prefixKraus]
  change WireFam.matReindex
    (((wireSplit a (⟨i, by omega⟩ : Fin (k + m)) (by omega)).prodCongr
        (wireSplit b (⟨i, by omega⟩ : Fin (k + m)) (by omega))).trans
      (regroupEquiv a (Fin (k + m - 1) → a) b (Fin (k + m - 1) → b)))
    (Matrix.kronecker (prefixOp (k := k) (m := m) KA (fun j => (v j).1))
      (prefixOp (k := k) (m := m) KB (fun j => (v j).2))) = _
  rw [WireFam.matReindex_trans_apply]
  rw [WireFam.matReindex_kronecker_prodCongr]
  have hA := matReindex_wireSplit_prefixOp (k := k) (m := m) KA (fun j => (v j).1) hi
  have hB := matReindex_wireSplit_prefixOp (k := k) (m := m) KB (fun j => (v j).2) hi
  rw [hA, hB]
  rw [matReindex_regroup_kron]
  rw [show Matrix.kronecker (1 : CMatrix a) (1 : CMatrix b) = (1 : CMatrix (Prod a b)) from
    Matrix.one_kronecker_one]

private theorem matReindex_split_testedFirst {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (k m i : ℕ) (hi : i < k) :
    WireFam.matReindex
        (splitEquiv a b (⟨i, by omega⟩ : Fin (k + m)) (by omega))
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix) =
      Matrix.kronecker ρ.matrix
        (((ρ.tensorPowerBipartite (k + m - 1)).reindex
          (pairFunEquiv a b (k + m - 1)).symm).matrix) := by
  have hsymm : ∀ (v : Prod a b) (r : FunPair a b (k + m - 1)),
      (splitEquiv a b (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v, r) =
        ((wireSplit a (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v.1, r.1),
         (wireSplit b (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v.2, r.2)) := by
    intro v r
    rfl
  ext ⟨v, r⟩ ⟨v', r'⟩
  rw [WireFam.matReindex_apply, hsymm, hsymm,
    tensorPowerBipartite_reindex_pairTestedFirst_apply]
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply,
    tensorPowerBipartite_reindex_pairFun_apply]
  set x1 : Fin (k + m) → a :=
    (wireSplit a (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v.1, r.1) with hx1
  set x2 : Fin (k + m) → b :=
    (wireSplit b (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v.2, r.2) with hx2
  set y1 : Fin (k + m) → a :=
    (wireSplit a (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v'.1, r'.1) with hy1
  set y2 : Fin (k + m) → b :=
    (wireSplit b (⟨i, by omega⟩ : Fin (k + m)) (by omega)).symm (v'.2, r'.2) with hy2
  rw [← Equiv.prod_comp (finCongr (by omega : k + m - 1 + 1 = k + m))
    (fun j : Fin (k + m) => ρ.matrix (x1 j, x2 j) (y1 j, y2 j))]
  show (∏ j : Fin (k + m - 1 + 1),
      ρ.matrix (x1 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j),
                x2 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
               (y1 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j),
                y2 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))) = _
  rw [Fin.prod_univ_succAbove (fun j : Fin (k + m - 1 + 1) =>
      ρ.matrix (x1 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j),
                x2 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j))
               (y1 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j),
                y2 (Fin.cast (by omega : k + m - 1 + 1 = k + m) j)))
    (⟨i, by omega⟩ : Fin (k + m - 1 + 1))]
  have hpivot :
      ρ.matrix (x1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            (⟨i, by omega⟩ : Fin (k + m - 1 + 1))),
          x2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            (⟨i, by omega⟩ : Fin (k + m - 1 + 1))))
        (y1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            (⟨i, by omega⟩ : Fin (k + m - 1 + 1))),
          y2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            (⟨i, by omega⟩ : Fin (k + m - 1 + 1)))) = ρ.matrix v v' := by
    have hidx : Fin.cast (by omega : k + m - 1 + 1 = k + m)
        (⟨i, by omega⟩ : Fin (k + m - 1 + 1)) = (⟨i, by omega⟩ : Fin (k + m)) := Fin.ext rfl
    rw [hidx]
    have hx1s : x1 (⟨i, by omega⟩ : Fin (k + m)) = v.1 := by
      rw [hx1]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) v.1 r.1
    have hx2s : x2 (⟨i, by omega⟩ : Fin (k + m)) = v.2 := by
      rw [hx2]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) v.2 r.2
    have hy1s : y1 (⟨i, by omega⟩ : Fin (k + m)) = v'.1 := by
      rw [hy1]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) v'.1 r'.1
    have hy2s : y2 (⟨i, by omega⟩ : Fin (k + m)) = v'.2 := by
      rw [hy2]
      exact wireSplit_symm_self (⟨i, by omega⟩ : Fin (k + m)) (by omega) v'.2 r'.2
    rw [hx1s, hx2s, hy1s, hy2s]
  have hterm : ∀ j' : Fin (k + m - 1),
      ρ.matrix (x1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')),
          x2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')))
        (y1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')),
          y2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
            ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j'))) =
      ρ.matrix (r.1 j', r.2 j') (r'.1 j', r'.2 j') := by
    intro j'
    have hx1r : x1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
        ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) = r.1 j' := by
      rw [hx1]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) v.1 r.1 j'
    have hx2r : x2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
        ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) = r.2 j' := by
      rw [hx2]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) v.2 r.2 j'
    have hy1r : y1 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
        ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) = r'.1 j' := by
      rw [hy1]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) v'.1 r'.1 j'
    have hy2r : y2 (Fin.cast (by omega : k + m - 1 + 1 = k + m)
        ((⟨i, by omega⟩ : Fin (k + m - 1 + 1)).succAbove j')) = r'.2 j' := by
      rw [hy2]
      exact wireSplit_symm_succAbove (⟨i, by omega⟩ : Fin (k + m)) (by omega) v'.2 r'.2 j'
    rw [hx1r, hx2r, hy1r, hy2r]
  rw [hpivot]
  congr 1
  exact Finset.prod_congr rfl fun j' _ => hterm j'


private def testedFirstMatrix {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (k m : ℕ) :
    CMatrix (FunPair a b (k + m)) :=
  ((ρ.tensorPowerBipartite (m + k)).reindex (pairTestedFirstEquiv a b k m).symm).matrix

private def prefixKrausOfScore {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m : ℕ) {i : ℕ}
    (v : Fin i → Fin S.score.card) : CMatrix (FunPair a b (k + m)) :=
  prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
    (fun j => S.equiv.symm (v j))

private theorem pairWireMarginal_prefix_iid {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m i : ℕ) (hi : i < k)
    (v : Fin i → Fin S.score.card) :
    pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega)
        (prefixKrausOfScore S k m v * testedFirstMatrix ρ k m *
          (prefixKrausOfScore S k m v)ᴴ) =
      (((prefixKrausOfScore S k m v * testedFirstMatrix ρ k m *
          (prefixKrausOfScore S k m v)ᴴ).trace.re)) • ρ.matrix := by
  let P : CMatrix (FunPair a b (k + m)) := prefixKrausOfScore S k m v
  let τm : CMatrix (FunPair a b (k + m)) := testedFirstMatrix ρ k m
  change pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) (P * τm * Pᴴ) =
    (((P * τm * Pᴴ).trace.re)) • ρ.matrix
  let iFin : Fin (k + m) := ⟨i, by omega⟩
  let hpos : 0 < k + m := by omega
  let eS : FunPair a b (k + m) ≃ (Prod a b) × FunPair a b (k + m - 1) :=
    splitEquiv a b iFin hpos
  let PrestA : CMatrix (Fin (k + m - 1) → a) :=
    wireProd (testedWires i (k + m - 1))
      (fun j => if h : j.val < i then krausOfPOVM S.povmA (S.equiv.symm (v ⟨j.val, h⟩)).1 else 1)
  let PrestB : CMatrix (Fin (k + m - 1) → b) :=
    wireProd (testedWires i (k + m - 1))
      (fun j => if h : j.val < i then krausOfPOVM S.povmB (S.equiv.symm (v ⟨j.val, h⟩)).2 else 1)
  let R : CMatrix (FunPair a b (k + m - 1)) :=
    ((ρ.tensorPowerBipartite (k + m - 1)).reindex (pairFunEquiv a b (k + m - 1)).symm).matrix
  let Yrest : CMatrix (FunPair a b (k + m - 1)) :=
    Matrix.kronecker PrestA PrestB * R * (Matrix.kronecker PrestA PrestB)ᴴ
  have hP : WireFam.matReindex eS P =
      Matrix.kronecker (1 : CMatrix (Prod a b)) (Matrix.kronecker PrestA PrestB) := by
    simpa [P, prefixKrausOfScore, eS, splitEquiv, iFin, hpos, PrestA, PrestB]
      using (matReindex_split_prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA)
        (krausOfPOVM S.povmB) (fun j => S.equiv.symm (v j)) hi)
  have hτ : WireFam.matReindex eS τm = Matrix.kronecker ρ.matrix R := by
    simpa [τm, testedFirstMatrix, eS, splitEquiv, iFin, hpos, R]
      using (matReindex_split_testedFirst ρ k m i hi)
  have hfac : WireFam.matReindex eS (P * τm * Pᴴ) =
      Matrix.kronecker ρ.matrix Yrest := by
    rw [WireFam.matReindex_mul, WireFam.matReindex_mul,
      WireFam.matReindex_conjTranspose, hP, hτ]
    change ((1 : CMatrix (Prod a b)) ⊗ₖ (PrestA ⊗ₖ PrestB)) *
        (ρ.matrix ⊗ₖ R) * ((1 : CMatrix (Prod a b)) ⊗ₖ (PrestA ⊗ₖ PrestB))ᴴ =
      ρ.matrix ⊗ₖ Yrest
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Yrest]
    rfl
  have htrY : Yrest.trace = (P * τm * Pᴴ).trace := by
    have h := congrArg Matrix.trace hfac
    rw [WireFam.matReindex_trace,
      show Matrix.kronecker ρ.matrix Yrest = ρ.matrix ⊗ₖ Yrest from rfl] at h
    rw [Matrix.trace_kronecker, ρ.trace_eq_one, one_mul] at h
    exact h.symm
  have hτpos : τm.PosSemidef := by
    change (((ρ.tensorPowerBipartite (m + k)).reindex
      (pairTestedFirstEquiv a b k m).symm).matrix).PosSemidef
    exact ((ρ.tensorPowerBipartite (m + k)).reindex
      (pairTestedFirstEquiv a b k m).symm).pos
  have hPSD : (P * τm * Pᴴ).PosSemidef := hτpos.mul_mul_conjTranspose_same P
  have hYreal : (P * τm * Pᴴ).trace =
      ((((P * τm * Pᴴ).trace.re : ℂ))) := by
    apply Complex.ext
    · simp
    · simpa using (Matrix.PosSemidef.trace_nonneg hPSD).2.symm
  have hmarg : pairWireMarginal a b iFin hpos (P * τm * Pᴴ) =
      QIT.partialTraceB (WireFam.matReindex eS (P * τm * Pᴴ)) := rfl
  rw [hmarg]
  calc QIT.partialTraceB (WireFam.matReindex eS (P * τm * Pᴴ))
      = QIT.partialTraceB (Matrix.kronecker ρ.matrix Yrest) := by rw [hfac]
    _ = matrixScale Yrest.trace ρ.matrix := QIT.partialTraceB_kronecker ρ.matrix Yrest
    _ = matrixScale (((P * τm * Pᴴ).trace.re : ℂ)) ρ.matrix := by
          rw [htrY]
          exact congrArg (fun z => matrixScale z ρ.matrix) hYreal
    _ = (((P * τm * Pᴴ).trace.re : ℂ)) • ρ.matrix := by
          ext p q
          simp [matrixScale, smul_eq_mul]
    _ = (((P * τm * Pᴴ).trace.re)) • ρ.matrix := complex_smul_eq_real_smul _ _


/-! ### The product conditional mean -/

theorem condMean_eq_of_product {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (i : ℕ) (hi : i < k) (v : Fin i → Fin S.score.card)
    (h : SequentialTest.mass k
      (fun u => ((testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re) hi.le v ≠ 0) :
    SequentialTest.condMean k
      (fun u => ((testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re)
      (fun _ v => S.score.score (v (Fin.last _))) 0 hi v = S.score.mean := by
  let τρ : State (FunPair a b (k + m)) :=
    (ρ.tensorPowerBipartite (m + k)).reindex (pairTestedFirstEquiv a b k m).symm
  change SequentialTest.condMean k
      (fun u => ((testFun S k m).branch u τρ.matrix).trace.re)
      (fun _ v => S.score.score (v (Fin.last _))) 0 hi v = S.score.mean
  have h' : SequentialTest.mass k
      (fun u => ((testFun S k m).branch u τρ.matrix).trace.re) hi.le v ≠ 0 := by
    simpa [τρ] using h
  rw [condMean_eq_marginal_law S k m τρ i hi v h']
  set Y : CMatrix (FunPair a b (k + m)) :=
    prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
        (fun j => S.equiv.symm (v j)) * τρ.matrix *
      (prefixKraus (k := k) (m := m) (krausOfPOVM S.povmA) (krausOfPOVM S.povmB)
        (fun j => S.equiv.symm (v j)))ᴴ with hYdef
  have hmarg : pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) Y =
      (Y.trace.re) • ρ.matrix := by
    have hpri := pairWireMarginal_prefix_iid S k m i hi v
    simpa [prefixKrausOfScore, testedFirstMatrix, τρ, hYdef] using hpri
  have hmassY : SequentialTest.mass k
      (fun u => ((testFun S k m).branch u τρ.matrix).trace.re) hi.le v = Y.trace.re := by
    rw [mass_eq_trace_prefix S k m τρ i hi.le v, hYdef]
  have htr_ne : Y.trace.re ≠ 0 := by
    rw [← hmassY]
    exact h'
  have hterm : ∀ o : Fin S.cardA × Fin S.cardB,
      (pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) Y *
          Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re =
        Y.trace.re * (ρ.matrix *
          Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re := by
    intro o
    rw [hmarg, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hnum : (∑ o : Fin S.cardA × Fin S.cardB,
      (pairWireMarginal a b (⟨i, by omega⟩ : Fin (k + m)) (by omega) Y *
        Matrix.kronecker (S.povmA.effects o.1) (S.povmB.effects o.2)).trace.re *
        S.score.score (S.equiv o)) = Y.trace.re * S.score.mean := by
    simp_rw [hterm, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    exact S.hmean
  rw [hnum]
  field_simp [htr_ne]

/-! ### Helpers for the transport to `LocalTest` -/

private theorem channel_reindex_map_state {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : State α) :
    (Channel.reindex e).map σ.matrix = (σ.reindex e).matrix := by
  rw [channel_reindex_map_eq_matReindex]
  rfl

private theorem channel_reindex_map_trace {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : CMatrix α) :
    ((Channel.reindex e).map M).trace = M.trace := by
  rw [channel_reindex_map_eq_matReindex, WireFam.matReindex_trace]

private theorem state_reindex_symm_cancel {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : State α) :
    (σ.reindex e).reindex e.symm = σ := by
  apply State.ext
  ext i j
  simp [State.reindex_matrix, Matrix.submatrix_apply]

private theorem channel_reindex_map_state_symm_cancel {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : State β) :
    (Channel.reindex e).map ((σ.reindex e.symm).matrix) = σ.matrix := by
  rw [channel_reindex_map_state]
  exact congrArg State.matrix (state_reindex_symm_cancel e.symm σ)

private theorem testFun_branch_trace_re_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m : ℕ) (u : Fin k → Fin S.score.card)
    (σ : State (FunPair a b (k + m))) :
    0 ≤ ((testFun S k m).branch u σ.matrix).trace.re := by
  have hpsd := ((testFun S k m).branchTraceNonincreasingCP u).mapsPositive σ.matrix σ.pos
  exact (Matrix.PosSemidef.trace_nonneg hpsd).1

private theorem sum_branch_trace_re_eq_one {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m : ℕ) (τ : State (Pair a b (m + k))) :
    (∑ u : Fin k → Fin S.score.card,
      ((testFun S k m).branch u
        ((τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re) = 1 := by
  have h := congrArg Complex.re ((testFun S k m).sum_trace_branch
    ((τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix))
  rw [Complex.re_sum] at h
  rw [h]
  exact (τ.reindex (pairTestedFirstEquiv a b k m).symm).trace_re_eq_one

private theorem score_seq_eq_sum {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (Sl : LocalScore a b ρ) (k : ℕ)
    (u : Fin k → Fin Sl.card) :
    SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u =
      ∑ i : Fin k, Sl.score (u i) := by
  simp only [SequentialTest.score, SequentialTest.take]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlast : Fin.castLE (Nat.succ_le_of_lt i.2) (Fin.last i.1) = i := by
    apply Fin.ext
    simp
  simp [hlast]

private theorem acceptIndicator_eq_ite {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (Sl : LocalScore a b ρ) (k : ℕ)
    (u : Fin k → Fin Sl.card) :
    acceptIndicator Sl k u =
      (if (k : ℝ) * (Sl.mean - Sl.gap / 2) ≤
          SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u then 1 else 0) := by
  unfold acceptIndicator
  rw [score_seq_eq_sum Sl k u]

private theorem one_sub_acceptIndicator_eq_ite {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} (Sl : LocalScore a b ρ) (k : ℕ)
    (u : Fin k → Fin Sl.card) :
    (1 - acceptIndicator Sl k u) =
      (if SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u <
          (k : ℝ) * (Sl.mean - Sl.gap / 2) then 1 else 0) := by
  rw [acceptIndicator_eq_ite Sl k u]
  by_cases h : (k : ℝ) * (Sl.mean - Sl.gap / 2) ≤
      SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u
  · have hnot : ¬ SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u <
        (k : ℝ) * (Sl.mean - Sl.gap / 2) := not_lt.mpr h
    rw [ite_eq_left h, ite_eq_right hnot]
    norm_num
  · have hlt : SequentialTest.score k (fun _ v => Sl.score (v (Fin.last _))) u <
        (k : ℝ) * (Sl.mean - Sl.gap / 2) := lt_of_not_ge h
    rw [ite_eq_right h, ite_eq_left hlt]
    norm_num

private theorem localTest_branch_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m : ℕ) (u : Fin k → Fin S.score.card)
    (τ : State (Pair a b (m + k))) :
    (instrumentReindex (testFun S k m) (pairTestedFirstEquiv a b k m).symm
        (pairFunEquiv a b m)).branch u τ.matrix =
      (Channel.reindex (pairFunEquiv a b m)).map
        ((testFun S k m).branch u
          ((τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix)) := by
  simp only [instrumentReindex_branch, LinearMap.comp_apply, channel_reindex_map_state]

private theorem localTest_branch_trace_re_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (S : SeparatingMeasurement a b ρ) (k m : ℕ) (u : Fin k → Fin S.score.card)
    (τ : State (Pair a b (m + k))) :
    (((instrumentReindex (testFun S k m) (pairTestedFirstEquiv a b k m).symm
        (pairFunEquiv a b m)).branch u τ.matrix).trace.re) =
      ((testFun S k m).branch u
        ((τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re := by
  rw [instrumentReindex_trace, channel_reindex_map_state]


/-- **The concrete local test of the separating score**: the branch instrument
`testFun` on the function model, reindexed to the interface register
`Pair a b (m + k)` with the tested pairs first, with all four operational
fields discharged from the bridge lemmas. -/
noncomputable def localTestOfScore {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    LocalTest a b ρ S.score k m :=
  let T : FiniteInstrument (Pair a b (m + k)) (Pair a b m) (Fin k → Fin S.score.card) :=
    instrumentReindex (testFun S k m) (pairTestedFirstEquiv a b k m).symm (pairFunEquiv a b m)
  { test := instrumentReindex (testFun S k m) (pairTestedFirstEquiv a b k m).symm
      (pairFunEquiv a b m)
    htypeI := by
      let Sl : LocalScore a b ρ := S.score
      let τρ : State (FunPair a b (k + m)) :=
        (ρ.tensorPowerBipartite (m + k)).reindex (pairTestedFirstEquiv a b k m).symm
      let w : (Fin k → Fin S.score.card) → ℝ :=
        fun u => ((testFun S k m).branch u τρ.matrix).trace.re
      have hw : ∀ u, 0 ≤ w u := fun u => testFun_branch_trace_re_nonneg S k m u τρ
      have hX0 : ∀ (i : ℕ) (v : Fin (i + 1) → Fin S.score.card),
          0 ≤ S.score.score (v (Fin.last _)) := fun i v => S.score.hscore0 _
      have hX1 : ∀ (i : ℕ) (v : Fin (i + 1) → Fin S.score.card),
          S.score.score (v (Fin.last _)) ≤ 1 := fun i v => S.score.hscore1 _
      have hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin S.score.card),
          SequentialTest.mass k w h.le v ≠ 0 →
            SequentialTest.condMean k w (fun _ v => S.score.score (v (Fin.last _))) 0 h v =
              Sl.mean := by
        intro i h v hm
        exact condMean_eq_of_product S k m i h v (by simpa [w, τρ] using hm)
      have hseq := SequentialTest.typeI_error_baseTwo (m := S.score.card) k w hw
        (fun _ v => S.score.score (v (Fin.last _))) hX0 hX1 Sl.mean 0 hμ Sl.hgap
      have hsum1 : (∑ u : Fin k → Fin S.score.card, w u) = 1 := by
        simpa [w, τρ] using
          (sum_branch_trace_re_eq_one S k m (ρ.tensorPowerBipartite (m + k)))
      have hseq' : (∑ u : Fin k → Fin S.score.card,
          w u * (if SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u <
              (k : ℝ) * (Sl.mean - Sl.gap / 2) then 1 else 0)) ≤
          (2 : ℝ) ^ (-(k : ℝ) * scoreRate Sl) := by
        simpa [hsum1, scoreRate, one_mul] using hseq
      calc (∑ u : Fin k → Fin S.score.card,
          (1 - acceptIndicator S.score k u) *
            ((T.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re))
          = ∑ u : Fin k → Fin S.score.card,
              w u * (if SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u <
                  (k : ℝ) * (Sl.mean - Sl.gap / 2) then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hT : ((T.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) = w u := by
              simpa [T, w, τρ] using
                localTest_branch_trace_re_eq S k m u (ρ.tensorPowerBipartite (m + k))
            rw [one_sub_acceptIndicator_eq_ite S.score k u, hT]
            ring
        _ ≤ (2 : ℝ) ^ (-(k : ℝ) * scoreRate S.score) := hseq'
    htypeII := by
      intro τ' hτ'
      let w : (Fin k → Fin S.score.card) → ℝ :=
        fun u => ((testFun S k m).branch u
          ((τ'.reindex (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re
      have hw : ∀ u, 0 ≤ w u := fun u =>
        testFun_branch_trace_re_nonneg S k m u
          (τ'.reindex (pairTestedFirstEquiv a b k m).symm)
      have hX0 : ∀ (i : ℕ) (v : Fin (i + 1) → Fin S.score.card),
          0 ≤ S.score.score (v (Fin.last _)) := fun i v => S.score.hscore0 _
      have hX1 : ∀ (i : ℕ) (v : Fin (i + 1) → Fin S.score.card),
          S.score.score (v (Fin.last _)) ≤ 1 := fun i v => S.score.hscore1 _
      have hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin S.score.card),
          SequentialTest.mass k w h.le v ≠ 0 →
            SequentialTest.condMean k w (fun _ v => S.score.score (v (Fin.last _))) 0 h v ≤
              S.score.mean - S.score.gap := by
        intro i h v hm
        exact condMean_le_of_separable S k m hτ' i h v (by simpa [w] using hm)
      have hseq := SequentialTest.typeII_error_baseTwo (m := S.score.card) k w hw
        (fun _ v => S.score.score (v (Fin.last _))) hX0 hX1 S.score.mean 0 S.score.hgap hμ
      have hsum1 : (∑ u : Fin k → Fin S.score.card, w u) = 1 := by
        simpa [w] using sum_branch_trace_re_eq_one S k m τ'
      have hseq' : (∑ u : Fin k → Fin S.score.card,
          w u * (if (k : ℝ) * (S.score.mean - S.score.gap / 2) ≤
              SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u then 1 else 0)) ≤
          (2 : ℝ) ^ (-(k : ℝ) * scoreRate S.score) := by
        simpa [hsum1, scoreRate, one_mul] using hseq
      calc (∑ u : Fin k → Fin S.score.card,
          acceptIndicator S.score k u *
            ((T.branch u τ'.matrix).trace.re))
          = ∑ u : Fin k → Fin S.score.card,
              w u * (if (k : ℝ) * (S.score.mean - S.score.gap / 2) ≤
                  SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hT : ((T.branch u τ'.matrix).trace.re) = w u := by
              simpa [T, w] using localTest_branch_trace_re_eq S k m u τ'
            rw [acceptIndicator_eq_ite S.score k u, hT]
            ring
        _ ≤ (2 : ℝ) ^ (-(k : ℝ) * scoreRate S.score) := hseq'
    hproduct := by
      intro u
      let τρ : State (FunPair a b (k + m)) :=
        (ρ.tensorPowerBipartite (m + k)).reindex (pairTestedFirstEquiv a b k m).symm
      let XR : CMatrix (FunPair a b m) :=
        ((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix
      let r : ℝ := ((testFun S k m).branch u τρ.matrix).trace.re
      have hT : T.branch u (ρ.tensorPowerBipartite (m + k)).matrix =
          (Channel.reindex (pairFunEquiv a b m)).map ((testFun S k m).branch u τρ.matrix) := by
        simpa [T, τρ] using localTest_branch_apply S k m u (ρ.tensorPowerBipartite (m + k))
      have hbr' : (testFun S k m).branch u τρ.matrix = r • XR := by
        simpa [r, XR, τρ] using branch_product S k m u
      have hfinal : T.branch u (ρ.tensorPowerBipartite (m + k)).matrix =
          r • (ρ.tensorPowerBipartite m).matrix := by
        rw [hT, hbr', LinearMap.map_smul_of_tower]
        congr 1
        simpa [XR] using
          channel_reindex_map_state_symm_cancel (pairFunEquiv a b m) (ρ.tensorPowerBipartite m)
      have htr : ((T.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) = r := by
        simpa [T, τρ, r] using
          localTest_branch_trace_re_eq S k m u (ρ.tensorPowerBipartite (m + k))
      calc T.branch u (ρ.tensorPowerBipartite (m + k)).matrix
          = r • (ρ.tensorPowerBipartite m).matrix := hfinal
        _ = (((T.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re)) •
              (ρ.tensorPowerBipartite m).matrix := by rw [htr]
    hpiani := by
      intro τ' hτ' u
      rw [localTest_branch_apply, channel_reindex_map_eq_matReindex]
      have hY : SubSeparable ((testFun S k m).branch u
          ((τ'.reindex (pairTestedFirstEquiv a b k m).symm).matrix)) :=
        branch_subSeparable S k m hτ' u
      simpa [pairFunEquiv] using
        (subSeparable_reindex ((tensorPowerEquiv (a := a) m).symm)
          ((tensorPowerEquiv (a := b) m).symm) hY) }

end

end Decoupling.Converse

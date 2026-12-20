import Decoupling.Converse.LocalTestConstruction

/-!
Regression checks for the wire calculus, the concrete tree and the sequential
bridge of the local test: the public interface, the structural lemmas and the
four tree lemmas restated verbatim, the empty wire set as a concrete instance,
and the bridge lemmas restated verbatim with the kernel dependencies
(`propext`, `Classical.choice`, `Quot.sound`) of the main results.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

#check FunPair
#check wireProd
#check embedFirst
#check testedWires
#check recordOp
#check prefixOp
#check wireKraus
#check wireInstrument
#check krausOfPOVM
#check recordEquiv
#check testFun
#check localTestProtocolFun
#check localTestBranchFun
#check pairTestedFirstEquiv
#check pairFunEquiv

/-- Multiplication of wire operators, restated verbatim. -/
example {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n))
    (F G : Fin n → CMatrix a) :
    wireProd S F * wireProd S G = wireProd S (fun j => F j * G j) :=
  wireProd_mul S F G

/-- The adjoint of a wire operator, restated verbatim. -/
example {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n))
    (F : Fin n → CMatrix a) :
    (wireProd S F)ᴴ = wireProd S (fun j => (F j)ᴴ) :=
  wireProd_conjTranspose S F

/-- The identity wire family gives the identity operator, restated verbatim. -/
example {n : ℕ} {a : Type} [Fintype a] [DecidableEq a] (S : Finset (Fin n)) :
    wireProd S (fun _ : Fin n => (1 : CMatrix a)) = 1 :=
  wireProd_one S

/-- `embedFirst` is an isometry, restated verbatim. -/
example {k m : ℕ} {a : Type} [Fintype a] [DecidableEq a] (q : Fin k → a) :
    (embedFirst (m := m) q * (embedFirst (m := m) q)ᴴ : CMatrix (Fin m → a)) = 1 :=
  embedFirst_isometry q

/-- The total of the instrument is the realization of the tree, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (X : CMatrix (FunPair a b (k + m))) :
    (testFun S k m).total.map X = (localTestProtocolFun S k m).realization.map X :=
  testFun_total_eq_localTestProtocolFun S k m X

/-- The tree consumes no Bell pair, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    (localTestProtocolFun S k m).maxBellCost = 0 :=
  localTestProtocolFun_maxBellCost S k m

/-- The branch of the instrument is the classical path of the tree, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u = localTestBranchFun S k m u :=
  testFun_branch_eq_localTestBranchFun S k m u

/-- The realization of the tree is the sum of its classical paths, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    (localTestProtocolFun S k m).realization.map =
      ∑ u : Fin k → Fin S.score.card, localTestBranchFun S k m u :=
  localTestProtocolFun_realization_eq_sum_branchFun S k m

/-- The empty wire set is a concrete instance of the identity wire family. -/
example : wireProd (∅ : Finset (Fin 2)) (fun _ : Fin 2 => (1 : CMatrix (Fin 2))) = 1 :=
  wireProd_one ∅


#check testFun_branch_eq_ofKraus
#check sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix
#check sum_prefixKraus_conjTranspose_mul_self_of_prefix
#check mass_eq_trace_prefix
#check branch_subSeparable
#check pairWireOp
#check prefixKraus_snoc
#check condMean_eq_marginal_law
#check score_eq_sum
#check condMean_le_of_separable
#check branch_product
#check condMean_eq_of_product
#check localTestOfScore

/-- The Kraus form of a branch of `testFun`, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u =
      MatrixMap.ofKraus (fun p : (Fin k → a) × (Fin k → b) =>
        Matrix.kronecker (wireKraus (krausOfPOVM S.povmA) ((recordEquiv S k).symm u).1 p.1)
          (wireKraus (krausOfPOVM S.povmB) ((recordEquiv S k).symm u).2 p.2)) :=
  testFun_branch_eq_ofKraus S k m u

/-- The two-laboratory completeness identity of the prefixes, restated
verbatim. -/
example {a b : Type} [Fintype a]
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
        ((prefixOp (k := k) (m := m) KB vB)ᴴ * prefixOp (k := k) (m := m) KB vB) :=
  sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix KA hKA KB hKB hi vA vB

/-- The completeness identity of the prefixes in terms of `prefixKraus`,
restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a]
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
      (prefixKraus (k := k) (m := m) KA KB v)ᴴ * prefixKraus (k := k) (m := m) KA KB v :=
  sum_prefixKraus_conjTranspose_mul_self_of_prefix KA hKA KB hKB hi v

/-- The mass of a prefix is the trace of the prefix state, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (τ' : State (FunPair a b (k + m))) (i : ℕ) (hi : i ≤ k) (v : Fin i → Fin S.score.card) :
    SequentialTest.mass k (fun u => ((testFun S k m).branch u τ'.matrix).trace.re) hi v =
      (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) (fun j => S.equiv.symm (v j)) *
          τ'.matrix *
        (prefixKraus (krausOfPOVM S.povmA) (krausOfPOVM S.povmB) (fun j => S.equiv.symm (v j)))ᴴ).trace.re :=
  mass_eq_trace_prefix S k m τ' i hi v

/-- Every branch of `testFun` on a separable state is sub-separable, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    {τ : State (Pair a b (m + k))} (hτ : τ ∈ separableSet a b (m + k))
    (u : Fin k → Fin S.score.card) :
    SubSeparable ((testFun S k m).branch u (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix) :=
  branch_subSeparable S k m hτ u

/-- The prefix Kraus operator at a node extends by one wire operator, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB k m i : ℕ} (KA : Fin cardA → CMatrix a) (KB : Fin cardB → CMatrix b)
    (v : Fin i → Fin cardA × Fin cardB) (o : Fin cardA × Fin cardB) (hi : i < k) :
    prefixKraus (k := k) (m := m) KA KB (Fin.snoc v o) =
      pairWireOp (⟨i, by omega⟩ : Fin (k + m)) (Matrix.kronecker (KA o.1) (KB o.2)) *
        prefixKraus (k := k) (m := m) KA KB v :=
  prefixKraus_snoc KA KB v o hi

/-- The marginal law of the conditional mean at a prefix, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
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
            (fun j => S.equiv.symm (v j)))ᴴ).trace.re :=
  condMean_eq_marginal_law S k m τ' i hi v h

/-- The sequential score is the sum of the one-pair scores, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k : ℕ)
    (u : Fin k → Fin S.score.card) :
    SequentialTest.score k (fun _ v => S.score.score (v (Fin.last _))) u =
      ∑ i : Fin k, S.score.score (u i) :=
  score_eq_sum S k u

/-- Piani's conditional estimate on separable inputs, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    {τ : State (Pair a b (m + k))} (hτ : τ ∈ separableSet a b (m + k))
    (i : ℕ) (hi : i < k) (v : Fin i → Fin S.score.card)
    (h : SequentialTest.mass k
      (fun u => ((testFun S k m).branch u
        (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix).trace.re) hi.le v ≠ 0) :
    SequentialTest.condMean k
      (fun u => ((testFun S k m).branch u
        (τ.reindex (pairTestedFirstEquiv a b k m).symm).matrix).trace.re)
      (fun _ v => S.score.score (v (Fin.last _))) 0 hi v ≤ S.score.mean - S.score.gap :=
  condMean_le_of_separable S k m hτ i hi v h

/-- On the product input each branch is its trace times the suffix product
state, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (u : Fin k → Fin S.score.card) :
    (testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix) =
      (((testFun S k m).branch u
        (((ρ.tensorPowerBipartite (m + k)).reindex
          (pairTestedFirstEquiv a b k m).symm).matrix)).trace.re) •
        (((ρ.tensorPowerBipartite m).reindex (pairFunEquiv a b m).symm).matrix) :=
  branch_product S k m u

/-- On the product input the conditional mean at every positive-mass prefix is
the score mean, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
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
      (fun _ v => S.score.score (v (Fin.last _))) 0 hi v = S.score.mean :=
  condMean_eq_of_product S k m i hi v h

noncomputable section

/-- The concrete local test of the separating score has the expected interface
type. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : SeparatingMeasurement a b ρ) (k m : ℕ) :
    LocalTest a b ρ S.score k m :=
  localTestOfScore S k m

end

#print axioms Decoupling.Converse.testFun_branch_eq_ofKraus
#print axioms Decoupling.Converse.sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix
#print axioms Decoupling.Converse.sum_prefixKraus_conjTranspose_mul_self_of_prefix
#print axioms Decoupling.Converse.mass_eq_trace_prefix
#print axioms Decoupling.Converse.branch_subSeparable
#print axioms Decoupling.Converse.pairWireOp
#print axioms Decoupling.Converse.prefixKraus_snoc
#print axioms Decoupling.Converse.condMean_eq_marginal_law
#print axioms Decoupling.Converse.score_eq_sum
#print axioms Decoupling.Converse.condMean_le_of_separable
#print axioms Decoupling.Converse.branch_product
#print axioms Decoupling.Converse.condMean_eq_of_product
#print axioms Decoupling.Converse.localTestOfScore

end Decoupling.Converse

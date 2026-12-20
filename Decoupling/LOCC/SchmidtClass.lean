import Decoupling.LOCC.Core
import QIT.Protocols.LOCC.InstrumentEntanglement

/-!
# Schmidt classes are preserved by local operations

The Schmidt rank of a bipartite amplitude is the complex rank of its coefficient
matrix.  A `SchmidtClass D` operator is a nonnegative combination of rank-one
terms whose amplitudes have Schmidt rank at most `D`.

A product of two Kraus operators cannot increase the Schmidt rank.  Since every
completely positive map has a Kraus representation and every branch of an
adaptive LOCC tree is a sum of compositions of such products, the realization of
every multi-round LOCC protocol maps each Schmidt class into itself.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Coefficient matrix of a bipartite amplitude on `a × b`, with rows indexed
by the right system `b` and columns by the left system `a`. -/
def schmidtCoeff {a b : Type} (v : a × b → ℂ) : Matrix b a ℂ :=
  Matrix.of fun j i => v (i, j)

/-- Schmidt rank of a bipartite amplitude: the complex rank of its coefficient
matrix. -/
def schmidtRank {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (v : a × b → ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (schmidtCoeff v).toEuclideanLin)

/-- Operators that are nonnegative combinations of rank-one terms whose
amplitudes have Schmidt rank at most `D`. -/
def SchmidtClass {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (D : ℕ) (X : CMatrix (a × b)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → a × b → ℂ),
    (∀ i, 0 ≤ c i) ∧ (∀ i, schmidtRank (v i) ≤ D) ∧
      X = ∑ i, c i • rankOneMatrix (v i)

/-- A real scalar on a complex matrix is the same as its complex embedding. -/
theorem real_smul_cMatrix {a : Type} [Fintype a] [DecidableEq a] (c : ℝ) (M : CMatrix a) :
    c • M = ((c : ℂ) : ℂ) • M := by
  ext i j
  simp [Algebra.smul_def]

/-- A product of two local operators cannot increase the Schmidt rank. -/
theorem schmidtRank_le_bilocal {a a' b b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (KA : Matrix a' a ℂ) (KB : Matrix b' b ℂ) (v : a × b → ℂ) :
    schmidtRank (fun x : a' × b' => ∑ i : a, ∑ j : b, KA x.1 i * KB x.2 j * v (i, j)) ≤
      schmidtRank v := by
  have hcoeff : schmidtCoeff (fun x : a' × b' =>
      ∑ i : a, ∑ j : b, KA x.1 i * KB x.2 j * v (i, j)) =
      KB * schmidtCoeff v * Matrix.transpose KA := by
    ext j' i'
    simp [schmidtCoeff, Matrix.mul_apply, mul_assoc, mul_comm, Finset.mul_sum]
  rw [schmidtRank, hcoeff]
  have hcomp : (KB * schmidtCoeff v * Matrix.transpose KA).toEuclideanLin =
      KB.toEuclideanLin ∘ₗ
        ((schmidtCoeff v).toEuclideanLin ∘ₗ (Matrix.transpose KA).toEuclideanLin) := by
    rw [show (KB * schmidtCoeff v * Matrix.transpose KA).toEuclideanLin =
        (KB * schmidtCoeff v).toEuclideanLin ∘ₗ (Matrix.transpose KA).toEuclideanLin from
      Matrix.toLpLin_mul 2 2 2 _ _]
    rw [show (KB * schmidtCoeff v).toEuclideanLin =
        KB.toEuclideanLin ∘ₗ (schmidtCoeff v).toEuclideanLin from
      Matrix.toLpLin_mul 2 2 2 _ _]
    exact LinearMap.comp_assoc _ _ _
  have hle : LinearMap.range ((schmidtCoeff v).toEuclideanLin ∘ₗ
      (Matrix.transpose KA).toEuclideanLin) ≤
      LinearMap.range (schmidtCoeff v).toEuclideanLin :=
    LinearMap.range_comp_le_range _ _
  rw [hcomp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono hle)

/-- The maximally correlated amplitude `|ii>` on a system paired with itself has
full Schmidt rank. -/
theorem schmidtRank_identity {T : Type} [Fintype T] [DecidableEq T] :
    schmidtRank (fun x : T × T => if x.1 = x.2 then (1 : ℂ) else 0) = Fintype.card T := by
  show Module.finrank ℂ (LinearMap.range
    (schmidtCoeff (fun x : T × T => if x.1 = x.2 then (1 : ℂ) else 0)).toEuclideanLin) =
      Fintype.card T
  rw [show schmidtCoeff (fun x : T × T => if x.1 = x.2 then (1 : ℂ) else 0) =
      (1 : Matrix T T ℂ) from by
      ext i j; simp [schmidtCoeff, Matrix.one_apply, eq_comm],
    show (1 : Matrix T T ℂ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    LinearMap.range_id, finrank_top, finrank_euclideanSpace]

/-- The zero amplitude has Schmidt rank zero. -/
theorem schmidtRank_zero {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    schmidtRank (fun _ : a × b => (0 : ℂ)) = 0 := by
  have hzero : ((0 : Matrix b a ℂ)).toEuclideanLin = 0 := by
    ext x i
    simp [Matrix.toEuclideanLin]
  show Module.finrank ℂ
      (LinearMap.range (schmidtCoeff (fun _ : a × b => (0 : ℂ))).toEuclideanLin) = 0
  rw [show schmidtCoeff (fun _ : a × b => (0 : ℂ)) = 0 from rfl, hzero, LinearMap.range_zero]
  simp

namespace SchmidtClass

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A nonnegative multiple of one rank-one term of small Schmidt rank. -/
theorem smul_rankOne (D : ℕ) (c : ℝ) (v : a × b → ℂ) (hc : 0 ≤ c)
    (hv : schmidtRank v ≤ D) : SchmidtClass D (c • rankOneMatrix v) :=
  ⟨1, fun _ => c, fun _ => v, fun i => hc, fun i => hv, by simp⟩

/-- Scaling by a nonnegative constant preserves membership. -/
theorem smul {D : ℕ} {c : ℝ} (hc : 0 ≤ c) {X : CMatrix (a × b)}
    (hX : SchmidtClass D X) : SchmidtClass D (c • X) := by
  obtain ⟨m, d, v, hd, hv, rfl⟩ := hX
  refine ⟨m, fun i => c * d i, v, fun i => mul_nonneg hc (hd i), hv, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

/-- The zero operator is in every class. -/
theorem zero (D : ℕ) : SchmidtClass D (0 : CMatrix (a × b)) := by
  have h := smul_rankOne D 0 (fun _ => (0 : ℂ)) (by norm_num)
    ((schmidtRank_zero (a := a) (b := b)).trans_le (Nat.zero_le D))
  simpa using h

/-- The class is closed under addition. -/
theorem add {D : ℕ} {X Y : CMatrix (a × b)} (hX : SchmidtClass D X)
    (hY : SchmidtClass D Y) : SchmidtClass D (X + Y) := by
  obtain ⟨m, c, v, hc, hv, rfl⟩ := hX
  obtain ⟨m', d, w, hd, hw, rfl⟩ := hY
  refine ⟨m + m', Fin.addCases c d, Fin.addCases v w, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hc i
    | right i => simpa using hd i
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hv i
    | right i => simpa using hw i
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- The class is closed under finite sums over an initial segment. -/
theorem sum_fin {D : ℕ} (m : ℕ) (F : Fin m → CMatrix (a × b))
    (hF : ∀ i, SchmidtClass D (F i)) : SchmidtClass D (∑ i, F i) := by
  induction m with
  | zero => simpa using SchmidtClass.zero D
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      exact (hF 0).add (ih (fun i => F i.succ) (fun i => hF i.succ))

/-- The class is closed under finite sums. -/
theorem sum {D : ℕ} {ι : Type} [Fintype ι] (F : ι → CMatrix (a × b))
    (hF : ∀ i, SchmidtClass D (F i)) : SchmidtClass D (∑ i, F i) := by
  classical
  have h := sum_fin (D := D) (Fintype.card ι) (fun i => F ((Fintype.equivFin ι).symm i))
    (fun i => hF ((Fintype.equivFin ι).symm i))
  rw [Fintype.sum_equiv (Fintype.equivFin ι) F
    (fun i => F ((Fintype.equivFin ι).symm i)) (fun x => by simp)]
  exact h

end SchmidtClass

section Kraus

variable {a a' b b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']

/-- A product of two Kraus families preserves every Schmidt class. -/
theorem SchmidtClass.kron_ofKraus {D : ℕ} {κA κB : Type} [Fintype κA] [Fintype κB]
    (KA : κA → Matrix a' a ℂ) (KB : κB → Matrix b' b ℂ) {X : CMatrix (a × b)}
    (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron (MatrixMap.ofKraus KA) (MatrixMap.ofKraus KB) X) := by
  obtain ⟨m, c, v, hc, hv, rfl⟩ := hX
  rw [map_sum]
  apply SchmidtClass.sum
  intro i
  rw [real_smul_cMatrix, map_smul, ← real_smul_cMatrix,
    ← FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus KA KB (v i),
    Finset.smul_sum]
  apply SchmidtClass.sum
  intro k
  exact SchmidtClass.smul_rankOne D (c i) _ (hc i)
    ((schmidtRank_le_bilocal (KA k.1) (KB k.2) (v i)).trans (hv i))

/-- Every product of two completely positive trace-nonincreasing maps preserves
every Schmidt class. -/
theorem SchmidtClass.kron {D : ℕ} {Φ : MatrixMap a a'} {Ψ : MatrixMap b b'}
    (hΦ : MatrixMap.TraceNonincreasingCP Φ) (hΨ : MatrixMap.TraceNonincreasingCP Ψ)
    {X : CMatrix (a × b)} (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron Φ Ψ X) := by
  rw [← hΦ.ofKraus_kraus, ← hΨ.ofKraus_kraus]
  exact SchmidtClass.kron_ofKraus _ _ hX

/-- Tensoring a completely positive map with an identity on its right preserves
every Schmidt class. -/
theorem SchmidtClass.kron_id (D : ℕ) (r : Type) [Fintype r] [DecidableEq r]
    {Φ : MatrixMap a a'} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {X : CMatrix (a × r)}
    (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron Φ (Channel.idChannel r).map X) :=
  SchmidtClass.kron hΦ
    (MatrixMap.traceNonincreasingCP_of_tracePreserving (Channel.idChannel r).completelyPositive
      (Channel.idChannel r).tracePreserving) hX

/-- Tensoring a completely positive map with an identity on its left preserves
every Schmidt class. -/
theorem SchmidtClass.id_kron (D : ℕ) (r : Type) [Fintype r] [DecidableEq r]
    {Φ : MatrixMap b b'} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {X : CMatrix (r × b)}
    (hX : SchmidtClass D X) :
    SchmidtClass D (MatrixMap.kron (Channel.idChannel r).map Φ X) :=
  SchmidtClass.kron
    (MatrixMap.traceNonincreasingCP_of_tracePreserving (Channel.idChannel r).completelyPositive
      (Channel.idChannel r).tracePreserving) hΦ hX

end Kraus

/-- The realization of every adaptive multi-round LOCC protocol maps each
Schmidt class into itself. -/
theorem MultiRoundLOCC.schmidtClass_realization {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (D : ℕ) (P : MultiRoundLOCC a b c d) :
    ∀ {X : CMatrix (a × b)}, SchmidtClass D X →
      SchmidtClass D (P.realization.map X) := by
  induction P with
  | terminal Φ Ψ =>
      intro X hX
      exact SchmidtClass.kron
        (MatrixMap.traceNonincreasingCP_of_tracePreserving Φ.completelyPositive Φ.tracePreserving)
        (MatrixMap.traceNonincreasingCP_of_tracePreserving Ψ.completelyPositive Ψ.tracePreserving) hX
  | alice M _cost next ih =>
      intro X hX
      have hmap : ((MultiRoundLOCC.alice M _cost next).realization.map) X =
          ∑ result, (next result).realization.map
            (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X) := by
        simp only [MultiRoundLOCC.realization, instrumentChannel,
          FiniteInstrument.prodIdRight_branch, LinearMap.sum_apply, LinearMap.comp_apply]
      rw [hmap]
      apply SchmidtClass.sum
      intro result
      exact ih result (X := _) (SchmidtClass.kron_id D _ (M.branchTraceNonincreasingCP result) hX)
  | bob M _cost next ih =>
      intro X hX
      have hmap : ((MultiRoundLOCC.bob M _cost next).realization.map) X =
          ∑ result, (next result).realization.map
            (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X) := by
        simp only [MultiRoundLOCC.realization, instrumentChannel, prodIdLeft_branch,
          LinearMap.sum_apply, LinearMap.comp_apply]
      rw [hmap]
      apply SchmidtClass.sum
      intro result
      exact ih result (X := _) (SchmidtClass.id_kron D _ (M.branchTraceNonincreasingCP result) hX)
end

end Decoupling.LOCC

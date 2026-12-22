import HigherReconstruction.GZLiteralContinuity

/-! Reindex the actual complete path coefficients by their output degree.
Every coefficient of the original convolution uses finitely many cuts.
The degree-split sum below changes only the indexing of those same cuts.
No basis or chart on the externally supplied VdB tensor algebra is assumed. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree degree_append sumCuts sumCuts_add sumCuts_zero sumCuts_congr)
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

abbrev OriginalWeightPaths (q : GradedQuiver I J) (n : ℕ) :=
  {p : q.Path // wordDegree q p.arrows = n}

/-- Weight n denotes original cohomological degree −n. -/
def originalDegreeCoordinates :
    (q.Path → k) ≃ₗ[k] (∀ n, OriginalWeightPaths q n → k) where
  toFun x n p := x p.val
  invFun y p := y (wordDegree q p.arrows) ⟨p,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext n p
    obtain ⟨p,h⟩ := p
    subst n
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def originalDegreeCoordinateTopology :
    TopologicalSpace (∀ n, OriginalWeightPaths q n → k) :=
  pointTopology (fun x (p : Σ n, OriginalWeightPaths q n) => x p.1 p.2)

theorem originalDegreeCoordinates_continuous :
    @Continuous _ _ (productTopology (k:=k) (q:=q))
      (originalDegreeCoordinateTopology (k:=k) (q:=q)) originalDegreeCoordinates := by
  apply continuous_point
  intro p
  exact point_continuous (fun x : q.Path → k => fun l : q.Path => x l) p.2.val

theorem originalDegreeCoordinates_inverse_continuous :
    @Continuous _ _ (originalDegreeCoordinateTopology (k:=k) (q:=q))
      (productTopology (k:=k) (q:=q)) (originalDegreeCoordinates (k:=k) (q:=q)).symm := by
  apply continuous_point
  intro p
  exact point_continuous (fun x : ∀ n, OriginalWeightPaths q n → k =>
    fun l : Σ n, OriginalWeightPaths q n => x l.1 l.2)
      ⟨wordDegree q p.arrows,⟨p,rfl⟩⟩

def originalWeightSlice (n : ℕ) (x : q.Path → k) : q.Path → k :=
  fun p => if wordDegree q p.arrows = n then x p else 0

theorem originalWeightSlice_full (n : ℕ) (x : q.Path → k) (i : I) (l : List J) :
    full q (originalWeightSlice n x) i l =
      if wordDegree q l = n then full q x i l else 0 := by
  by_cases h : q.Composable i l
  · simp only [full,dif_pos h,originalWeightSlice]
  · simp only [full,dif_neg h,ite_self]

private theorem sameCut_sum_exchange {A T K : Type u} [AddCommMonoid K]
    (s : Finset T) (f : T → List A → List A → K) (w : List A) :
    sumCuts (fun l r => ∑ t ∈ s, f t l r) w = ∑ t ∈ s, sumCuts (f t) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,sumCuts_zero]
  | @insert t s ht ih =>
      simp only [Finset.sum_insert ht,sumCuts_add,ih]

/-- The two input rows selected by every actual cut of one output path.
There is no rearrangement of an infinite sum, and the suffix retains
the actual starting vertex of that cut. -/
theorem originalProd_same_output_degree (x y : q.Path → k) (p : q.Path) :
    prod x y p = ∑ j ∈ Finset.range (wordDegree q p.arrows + 1),
      prod (originalWeightSlice j x) (originalWeightSlice (wordDegree q p.arrows - j) y) p := by
  let m := wordDegree q p.arrows
  change sumCuts (fun l r => full q x p.start l * full q y (finish q p.start l) r) p.arrows =
    ∑ j ∈ Finset.range (m+1),
        sumCuts (fun l r => full q (originalWeightSlice j x) p.start l *
          full q (originalWeightSlice (m-j) y) (finish q p.start l) r) p.arrows
  rw [← sameCut_sum_exchange]
  apply sumCuts_congr
  intro l r h
  have hd : wordDegree q l + wordDegree q r = m := by
    rw [← degree_append,h]
  have hl : wordDegree q l ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (wordDegree q l)]
  · rw [originalWeightSlice_full,if_pos rfl,originalWeightSlice_full,
      if_pos (show wordDegree q r = m - wordDegree q l by omega)]
  · intro j _ hj
    rw [originalWeightSlice_full,if_neg (Ne.symm hj),zero_mul]
  · intro hj
    exact (hj hl).elim

#print axioms originalDegreeCoordinates_continuous
#print axioms originalDegreeCoordinates_inverse_continuous
#print axioms originalProd_same_output_degree
end HigherReconstruction.PCDual.GZ.Literal
end

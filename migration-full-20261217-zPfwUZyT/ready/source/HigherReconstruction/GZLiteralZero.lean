import HigherReconstruction.GZLiteralContinuity
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree degree_append sumCuts sumCuts_congr)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

abbrev DegreeZero (q : GradedQuiver I J) := {p : q.Path // wordDegree q p.arrows = 0}

def restrictZero : (q.Path → k) →ₗ[k] (DegreeZero q → k) :=
  LinearMap.pi fun p => LinearMap.proj p.val

def zeroExtend : (DegreeZero q → k) →ₗ[k] (q.Path → k) where
  toFun f p := if h : wordDegree q p.arrows=0 then f ⟨p,h⟩ else 0
  map_add' f g := by funext p; by_cases h : wordDegree q p.arrows = 0 <;> simp [h]
  map_smul' a f := by funext p; by_cases h : wordDegree q p.arrows = 0 <;> simp [h]

def prodZero (x y : DegreeZero q → k) : DegreeZero q → k :=
  restrictZero (prod (zeroExtend x) (zeroExtend y))

theorem full_zero_projection (x : q.Path → k) (v : I) (s : List J)
    (h : wordDegree q s = 0) :
    full q (zeroExtend (restrictZero x)) v s = full q x v s := by
  unfold full
  split
  · change (if h : wordDegree q s=0 then x ⟨v,s,‹q.Composable v s›⟩ else 0) = _
    rw [dif_pos h]
  · rfl

theorem restrict_mul (x y : q.Path → k) :
    restrictZero (prod x y) = prodZero (restrictZero x) (restrictZero y) := by
  funext p
  change CompletedPathProduct.mul q (full q x) (full q y) p.val.start p.val.arrows =
    CompletedPathProduct.mul q (full q (zeroExtend (restrictZero x)))
      (full q (zeroExtend (restrictZero y))) p.val.start p.val.arrows
  apply sumCuts_congr
  intro l r h
  have hsum : wordDegree q l + wordDegree q r = 0 := by
    rw [← degree_append,h]; exact p.property
  rw [full_zero_projection _ _ _ (by omega : wordDegree q l=0),
    full_zero_projection _ _ _ (by omega : wordDegree q r=0)]

theorem ext_zero {n : ℤ} {x : q.Path → k} (hx : homogeneous n x) (hn : n ≠ 0) :
    restrictZero x = 0 := by
  funext p
  apply hx
  unfold degree
  rw [p.property]
  exact fun h => hn (by omega)

theorem restrict_continuous :
    @Continuous _ _ (productTopology (k:=k) (q:=q))
      (pointTopology (fun (f : DegreeZero q → k) p => f p)) restrictZero :=
  continuous_point _ fun p => point_continuous (fun (f : q.Path → k) p => f p) p.val

#print axioms restrict_mul
#print axioms restrict_continuous
end HigherReconstruction.PCDual.GZ.Literal


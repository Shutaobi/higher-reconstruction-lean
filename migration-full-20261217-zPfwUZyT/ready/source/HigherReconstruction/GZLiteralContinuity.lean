import HigherReconstruction.GZLiteralArrow
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open PCTensor CompletedQuotient
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem continuous_of_product (d : Module.End k (q.Path → k))
    (h : @Continuous _ _ (productTopology (k:=k) (q:=q)) productTopology d)
    (p : q.Path) :
    @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun d p) :=
  by
    letI := weak k (Test k I J q)
    letI := productTopology (q:=q) (k:=k)
    letI : TopologicalSpace k := ⊥
    exact (point_continuous (fun (f : q.Path → k) p => f p) p).comp (h.comp chart_continuous)

def CoefficientDifferential.ofProduct (d : Module.End k (q.Path → k))
    (h : @Continuous _ _ (productTopology (k:=k) (q:=q)) productTopology d)
    (sq : ∀ x, d (d x) = 0) (grade : Grade d)
    (law : ∀ x y, d (prod x y) = prod (d x) y + prod (signed x) (d y)) :
    CoefficientDifferential (k:=k) q :=
  ⟨d,continuous_of_product d h,sq,grade,law⟩

#print axioms continuous_of_product
#print axioms CoefficientDifferential.ofProduct
end HigherReconstruction.PCDual.GZ.Literal


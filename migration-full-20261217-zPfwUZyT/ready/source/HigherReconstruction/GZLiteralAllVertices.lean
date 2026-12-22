import HigherReconstruction.GZLiteralZeroTheorem
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded Joint Finset
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] [Fintype I] {q : GradedQuiver I J}

theorem unit_sum : (∑ i : I, vertex (k:=k) (q:=q) i) = unit := by
  apply chart.values.injective
  rw [map_sum]
  funext p
  simp only [Finset.sum_apply,vertex,unit,LinearEquiv.apply_symm_apply]
  by_cases h : p.arrows=[]
  · simp [h]
  · simp [h]

variable (E : CoefficientDifferential (k:=k) q) (e : I) (S : Ordinary.PC k)

/-- Maps before forgetting the other marked vertices. The chosen degree-zero
lift data in S can come from the e_i in AdicRadical.initial. -/
structure AllVertices (v : I → Dual k S.space.V) where
  f : (DegreeZero q → k) →ₗ[k] Dual k S.space.V
  cont : @Continuous _ _ (pointTopology (fun (f : DegreeZero q → k) p => f p)) (weak k S.space.V) f
  boundary : ∀ x, homogeneous (-1) x → f (restrictZero (E.d x)) = 0
  marked : ∀ i, f (restrictZero (chart.values (vertex i))) = v i
  mult : ∀ x y, f (prodZero x y) = S.data.μ.f (pairing (f x) (f y))

namespace AllVertices
variable {E e S} {v : I → Dual k S.space.V} (F : AllVertices E S v)

def forget (free : v e = S.data.e) (complete : (∑ i, v i) = S.unit.one) :
    ZeroArrow E e S where
  f := F.f
  cont := F.cont
  boundary := F.boundary
  one := by rw [← unit_sum (k:=k) (q:=q),map_sum,map_sum,map_sum]; simpa only [F.marked] using complete
  vertex := (F.marked e).trans free
  mult := F.mult

#print axioms unit_sum
#print axioms forget
end AllVertices
end HigherReconstruction.PCDual.GZ.Literal


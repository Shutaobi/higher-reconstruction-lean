import HigherReconstruction.GZLiteralMask
import HigherReconstruction.JTSingle
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded Joint
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q) (e : I) (S : Ordinary.PC k)

/-- Only a map out of the degree-zero complete path piece into Λ.
Its chain condition is tested only on the actual degree-minus-one piece. -/
structure ZeroArrow where
  f : (DegreeZero q → k) →ₗ[k] Dual k S.space.V
  cont : @Continuous _ _ (pointTopology (fun (f : DegreeZero q → k) p => f p)) (weak k S.space.V) f
  boundary : ∀ x, homogeneous (-1) x → f (restrictZero (E.d x)) = 0
  one : f (restrictZero (chart.values unit)) = S.unit.one
  vertex : f (restrictZero (chart.values (vertex e))) = S.data.e
  mult : ∀ x y, f (prodZero x y) = S.data.μ.f (pairing (f x) (f y))

namespace ZeroArrow
variable {E e S} (F : ZeroArrow E e S)

def extend (h : Single S.space.data 0) : CoefficientArrow E e S where
  f := F.f.comp restrictZero
  cont := by
    letI := productTopology (q:=q) (k:=k)
    letI := pointTopology (fun (f : DegreeZero q → k) p => f p)
    letI := weak k S.space.V
    exact F.cont.comp restrict_continuous
  grade := by
    intro n x hx
    by_cases hn : n = 0
    · subst n; exact h _
    · change F.f (restrictZero x) ∈ S.space.data.pc.C n
      rw [ext_zero hx hn,map_zero]
      exact Submodule.zero_mem _
  comm := by
    intro x
    change F.f (restrictZero (E.d x)) = _
    rw [h.d_zero,← restrict_d]
    exact F.boundary _ (mask_grade (-1) x)
  one := F.one
  vertex := F.vertex
  mult := by
    intro x y
    change F.f (restrictZero (prod x y)) = _
    rw [restrict_mul]
    exact F.mult _ _

#print axioms extend
end ZeroArrow
end HigherReconstruction.PCDual.GZ.Literal


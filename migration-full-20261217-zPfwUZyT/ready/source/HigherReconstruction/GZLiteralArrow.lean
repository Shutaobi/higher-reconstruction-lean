import HigherReconstruction.GZLiteralPresentation
import HigherReconstruction.UBFinal
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def productTopology : TopologicalSpace (q.Path → k) :=
  pointTopology (fun f p => f p)

theorem chart_continuous :
    @Continuous _ _ (weak k (Test k I J q)) (productTopology (k:=k) (q:=q)) chart.values :=
  continuous_point (fun (f : q.Path → k) p => f p) chart.cont

variable (E : CoefficientDifferential (k:=k) q) (e : I) (S : Ordinary.PC k)

/-- Literal coefficient comparison to the original chosen model, before
deleting the marked vertex. This is the boundary for the external
marked quasi-isomorphism of VdB. -/
structure CoefficientArrow where
  f : (q.Path → k) →ₗ[k] Dual k S.space.V
  cont : @Continuous _ _ productTopology (weak k S.space.V) f
  grade : ∀ n x, homogeneous n x → f x ∈ S.space.data.pc.C n
  comm : ∀ x, f (E.d x) = S.space.data.pc.d (f x)
  one : f (chart.values unit) = S.unit.one
  vertex : f (chart.values (vertex e)) = S.data.e
  mult : ∀ x y, f (prod x y) = S.data.μ.f (pairing (f x) (f y))

namespace CoefficientArrow
variable {S E e} (F : CoefficientArrow E e S)

def chain : Chain (Raw.forget (E.differential.pc e)).space.pc (Raw.forget S).space.pc where
  f := F.f.comp chart.values.toLinearMap
  graded := by
    intro n x hx
    change F.f (chart.values x) ∈ S.space.data.pc.C n
    apply F.grade
    have hx' : x ∈ E.discreteModel.pc.C n := hx
    exact chart_grade rfl n x hx'
  comm := by
    intro x
    change F.f (chart.values (E.discreteModel.pc.d x)) = S.space.data.pc.d (F.f (chart.values x))
    rw [E.d_coeff,F.comm]

def raw (h : QuasiIso F.chain) :
    (Raw.forget S).data.Hom (Raw.forget (E.differential.pc e)).data where
  f := F.chain
  cont := by
    change @Continuous _ _ (weak k (Test k I J q)) (weak k S.space.V) (F.f ∘ chart.values)
    letI := weak k (Test k I J q)
    letI := productTopology (k:=k) (q:=q)
    letI := weak k S.space.V
    exact F.cont.comp chart_continuous
  one := F.one
  vertex := F.vertex
  mult := by
    intro x y
    change F.f (chart.values ((E.differential.algebra e).pointed.mul x y)) =
      S.data.pointed.mul (F.f (chart.values x)) (F.f (chart.values y))
    rw [AlgebraData.mul_eq,AlgebraData.mul_eq]
    change F.f (chart.values (convolution x y)) = _
    rw [CoefficientDifferential.coeff_mul]
    exact F.mult _ _
  quasi := h

#print axioms raw
end CoefficientArrow
end HigherReconstruction.PCDual.GZ.Literal


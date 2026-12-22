import HigherReconstruction.GZLiteralAllVertices
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open Ordinary Unbounded Joint
open PCTensor.Words PCTensor.Bar PCTensor.Faces
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower CompletedBarAdicProducts
open scoped Classical TensorProduct
universe u
variable {k I J R Λ : Type u} [Field k] [Fintype I] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (E : CoefficientDifferential (k:=k) q) (v : I → Λ)
local notation "𝓂" => IsLocalRing.maximalIdeal R
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- Precisely the marked map to the literal underlying original Λ,
not to another model of its completion. -/
structure OriginalArrow where
  f : (DegreeZero q → k) →ₗ[k] Λ
  cont : @Continuous _ _ (pointTopology (fun (f : DegreeZero q → k) p => f p))
    (adicBasis 𝓂 Λ).topology f
  boundary : ∀ x, homogeneous (-1) x → f (restrictZero (E.d x)) = 0
  marked : ∀ i, f (restrictZero (chart.values (vertex i))) = v i
  mult : ∀ x y, f (prodZero x y) = f x * f y

namespace OriginalArrow
variable {R E v} (F : OriginalArrow R E v) (X : HAdjoin.Data k Λ)

def lifted : AllVertices E (Canonical.start R X) (fun i => (Canonical.presentation R X).E (v i)) where
  f := (Canonical.presentation R X).E.toLinearMap.comp F.f
  cont := by
    letI := pointTopology (fun (f : DegreeZero q → k) p => f p)
    letI := (adicBasis 𝓂 Λ).topology
    letI := weak k (Canonical.start R X).space.V
    exact (Canonical.presentation R X).cont.comp F.cont
  boundary := by intro x hx; simp [F.boundary x hx]
  marked := by intro i; simp [F.marked i]
  mult := by
    intro x y
    let z := Canonical.presentation R X
    change z.E (F.f (prodZero x y)) =
      (Canonical.start R X).data.μ.f (pairing (z.E (F.f x)) (z.E (F.f y)))
    rw [F.mult,← AlgebraData.mul_eq]
    exact z.mul _ _

def zero (e : I) (free : v e = X.e) (total : ∑ i, v i = 1) :
    ZeroArrow E e (Canonical.start R X) := by
  let z := Canonical.presentation R X
  exact (F.lifted X).forget (show z.E (v e) = _ from by rw [free]; exact z.vertex)
    (show (∑ i, z.E (v i)) = _ from by rw [← map_sum,total]; exact z.one)

#print axioms lifted
#print axioms zero
end OriginalArrow
end HigherReconstruction.PCDual.GZ.Literal


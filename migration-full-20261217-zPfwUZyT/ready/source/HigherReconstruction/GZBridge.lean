import HigherReconstruction.GZPresentation
import HigherReconstruction.JCBridge

/-!
# §6.4: the ordinary algebraic h-adjunction reaches the actual reduced Ginzburg algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

open Ordinary Unbounded Joint
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts

variable {R Λ : Type u} [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

variable (R) (X : HigherReconstruction.HAdjoin.Data k Λ)
  {q e} [Fintype J] {W : Series k J} {T : PC k}
  (hc : Function.Bijective (scalar R X))
  (p : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T))
  (P : Presentation q e T W)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

/-- The external geometric input is the *original* marked Ginzburg
presentation and the continuous zigzag of underlying quasi-isomorphisms.
There is no assumed comparison after completion, no given deletion
quasi-isomorphism and no input about the projected potential. -/
def bridge : DG.Zigzag (Source.dg X) P.target.dg := by
  rw [←P.deleted_eq P.target]
  exact Canonical.bridge R X hc p P.chart.model

/-- The target can be *any* completed path-product realization with the
stated reduced potential, multiplication and differential. -/
def bridgeTo (S : Target q e (cut q e W)) :
    DG.Zigzag (Source.dg X) S.dg := by
  rw [←P.deleted_eq S]
  exact Canonical.bridge R X hc p P.chart.model

def comparison (S : Target q e (cut q e W)) (n : ℤ) :
    (whole (Source.dg X).gr).H n ≃ₗ[k] (whole S.dg.gr).H n :=
  (bridgeTo R X hc p P S).equiv n

#print axioms bridge
#print axioms bridgeTo
#print axioms comparison
end HigherReconstruction.PCDual.GZ

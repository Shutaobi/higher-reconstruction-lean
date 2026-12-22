import HigherReconstruction.JMMargin
import HigherReconstruction.HHAngularGraphComparison

/-!
# Literal origin and target from one common angular program
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe z
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
open ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow

namespace OneWidth

variable {K : Type z} [Field K] [LinearOrder K] {P : Palette k I} (A : Program K P)
  {o : Labels I} {W : ℕ} (hw : 1 < W) (ext : DR214 P o W)
  (d : (A.series o hw).DG o) (hW : 3 < W)
  (R : Palette k J) (L : Unary.Strict (evenWeights k I) (evenWeights k J))
  {f : MvPowerSeries I k} {g : MvPowerSeries J k}

include hW in
theorem boundary (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3) :
    EndpointRead (A.comparison o hw ext d) L
      ((A.geometry.family P).actual f) ((A.geometry.family R).actual g) f g := by
  refine ⟨A.origin o hw ext d hW hf,?_⟩
  rw [A.target o hw ext d hW R L hg]
  exact Relation.EqvGen.refl _

#print axioms boundary
end OneWidth
end HigherReconstruction.ResidueDual.Node.Chart


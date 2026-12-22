import HigherReconstruction.JMBoundary

/-!
# The common program gives uniform reads and needs no asserted covariance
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

namespace Equation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {k' : Type} [Field k'] [CharZero k']
  {K : Type z} [Field K] [LinearOrder K]
  {T : Palette k' (E.split M).normalized.residual} (A : Program K T)
  (U : Palette k' (F.split M).normalized.residual)
local notation "D₀" => A.geometry.family T
local notation "D₁" => A.geometry.family U

variable {o : Labels (E.split M).normalized.residual} {W : ℕ}
    (hw : 1 < W) (ext : DR214 T o W) (d : (A.series o hw).DG o) (hW : 3 < W)

include hW in
theorem program_reads : E.EndpointReads F M D₀ D₁ (A.comparison o hw ext d) := by
  intro f g hf hg L _
  exact OneWidth.boundary A hw ext d hW U L hf hg

include hW in
/-- This instance uses the one selected q even if many other routes
exist; covariant target equality holds before passing to components. -/
theorem program_boundary (x : E.SingleTrace F M D₀ D₁) :
    x.Boundary (A.comparison o hw ext d) :=
  OneWidth.boundary A hw ext d hW U x.L x.hf x.hg

#print axioms program_reads
#print axioms program_boundary
end Equation
end HigherReconstruction.ResidueDual.Node.Chart


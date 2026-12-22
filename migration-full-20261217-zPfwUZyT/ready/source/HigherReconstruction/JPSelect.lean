import HigherReconstruction.JOInput
import HigherReconstruction.HHAngularGraphReference

/-!
# Derive the two laws on one symmetrized chart before choosing an actual trace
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
open Motion

namespace Equation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {k' : Type} [Field k'] [CharZero k']
  {K : Type z} [Field K] [LinearOrder K]
  {T : Palette k' (E.split M).normalized.residual} (C : Charts K T)
  (U : Palette k' (F.split M).normalized.residual)
local notation "D₀" => C.geometry.family T
local notation "D₁" => C.geometry.family U

open OneWidth
variable (D : Core (k':=k') k)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (h : C.PolynomialIdentity)
  (ext : DR222Interval T C.labels (width (E.split M).normalized.residual))
  (dr' : DR22 T C.labels (width (E.split M).normalized.residual))
  (r : E.ReadPoint F M)

include h ext in
/-- The source has a polarized law because polynomial Stokes on the
signed, symmetrized table gives all cubic MC vertices. The interval
theorem supplies the required constant-vertex special case. -/
theorem first_law : (C.geometry.family T).A4 := by
  let i := (E.split M).normalized.residual
  exact C.program.pure_a4_of_mc (large i) (C.all_mc ext.vertex (hW i) h)

/-- No DG assumption on the unsymmetrized table and no second table.
The selected residual count supplies the provisional target law. -/
def for_charts (a : C.PolynomialIdentity)
    (e : DR222Interval T C.labels (width (E.split M).normalized.residual))
    (x : E.ReadPoint F M) (B : Core (k':=k') k) :
    E.Selector F M (C.geometry.family T) (C.geometry.family U) := by
  have s := E.first_law M C a e
  exact ⟨B.change,B.ex,B.crossing,B.unique,s,C.geometry.polarized_by_rank T U x.1 s⟩

#print axioms first_law
#print axioms for_charts
end Equation
end HigherReconstruction.ResidueDual.Node.Chart


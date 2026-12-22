import HigherReconstruction.D5GeoPointA5
import HigherReconstruction.DiagonalAngularCFScalarOrdered

/-!
# The ordered real chart for the actual D5 split

The ordered wedge palette is not definitionally Palette.choose. The
source law and even DR theorem are both at the ordered palette. On the
second side we keep precisely the palette of the pointed D5 application.
The equation, residual coordinates, label order and width never change.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open ResidueDual.Node.Chart Moment.Transfer
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
open ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow
open Motion Motion.Stokes.Configuration
open OneWidth Characteristic.Unfold
attribute [local instance] local_ring noeth four
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 11000
universe z
variable {K k' : Type} [Field K] [CharZero K] [Field k'] [CharZero k']
    {Z : Type z} [Field Z] [LinearOrder Z] (c : K) (M : Morse K)
    {l : Type} [Field l] [CharZero l] (μ : Star.Analytic Z l) (σ : l →+* k')

abbrev orderedSource (L : Type) [Field L] [CharZero L] :=
  Unsuspend.Scalar.palette (k:=L) ((germ c).orderA5 M)

structure Measured where
  packet : ResidueDual.Node.Chart.Core (k':=k') K
  chev : Moser.AffineZariski.ChevalleyOpen K
  nul : Moser.InverseLimit.AffineNullstellensatz K
  cos : Graph.COS41.{0,0} k'
  odd : DRComponentInput k' (residual c M).residual
  realLaw : Unsuspend.PropositionA5 μ ((germ c).orderA5 M) (orderedSource c M l)
  even : DR22 (orderedSource c M k') ((germ c).orderA5 M) 13

namespace Measured
variable {c M μ} (p : Measured (k':=k') c M μ)
include σ p in
theorem reflect {d : K} (r : (germ c).ReadPoint (germ d) M) :
    (germ c).ResidualContact (germ d) M := by
  let o := (germ c).orderA5 M
  let P := orderedSource c M k'
  let C := Cubic.selected (μ.changeScalar σ) o P
  have law : Motion.Stokes.Configuration.A5 (μ.changeScalar σ) o P :=
    Unsuspend.Scalar.measured_A5_change o σ μ p.realLaw
  have test : Ordinary.Test C :=
    (Ordinary.test_iff C).mpr ((polynomial_iff (μ.changeScalar σ) o P).mp law)
  have dr : DR22 P o (width (residual c M).residual) := by
    rw [width_actual]
    exact p.even
  exact (germ c).from_direct (germ d) M C ((germ d).paletteA5 M k')
    p.packet p.chev p.nul p.cos (fun _ => p.odd) test dr r

#print axioms orderedSource
#print axioms reflect
end Measured
end HigherReconstruction.D5Contact.Formal.Geometry.First

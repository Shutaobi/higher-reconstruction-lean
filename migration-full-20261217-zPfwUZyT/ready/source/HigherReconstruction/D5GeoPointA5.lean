import HigherReconstruction.D5GeoRankRecover
import HigherReconstruction.JZA5

/-!
# A single pointed source in the actual D₅ branch

The second palette is synthesized from the other split; it is not a second
independent Stokes chart. The parity and width are calculated, not stipulated.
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
    (μ : Star.Analytic Z k')

/-- Imported tools with their actual indices. No contact, injectivity of a
map of components, or end-to-end comparison is an input field. -/
structure PointTools where
  packet : ResidueDual.Node.Chart.Core (k':=k') K
  chev : Moser.AffineZariski.ChevalleyOpen K
  nul : Moser.InverseLimit.AffineNullstellensatz K
  cos : Graph.COS41.{0,0} k'
  odd : DRComponentInput k' (residual c M).residual
  source : Motion.Stokes.Configuration.A5 μ ((germ c).orderA5 M) ((germ c).paletteA5 M k')
  even : DR22 ((germ c).paletteA5 M k') ((germ c).orderA5 M) 13

theorem width_actual : width (residual c M).residual = 13 := by
  unfold width
  have n : Fintype.card (residual c M).residual = 3 := (odd_rank c M).2.2
  rw [n]

namespace PointTools
variable {c M μ} {d : K} (z : PointTools c M μ)
include z

/-- Explicit pointed A.5 call at H_c,H_d. Only the source law is asked for.
The signed odd input is needed (there is no even escape branch). -/
theorem reflect (r : (germ c).ReadPoint (germ d) M) :
    (germ c).ResidualContact (germ d) M := by
  have dr : DR22 ((germ c).paletteA5 M k') ((germ c).orderA5 M)
      (width (residual c M).residual) := by
    rw [width_actual]
    exact z.even
  exact (germ c).from_A5 (germ d) M μ z.packet z.chev z.nul z.cos
    (fun _ => z.odd) z.source dr r

theorem force (base : HHPrimitive.Block.RootCondition K) (r : OddRead c d M) :
    c = d :=
  (residual_parameters M base).mp (z.reflect ((odd_read_iff M).mpr r))

#print axioms width_actual
#print axioms reflect
#print axioms force
end PointTools
end HigherReconstruction.D5Contact.Formal.Geometry.First

import HigherReconstruction.D5GeoPointA5

/-!
# Keep the one actual comparison used in the marked contradiction

The signed odd comparator and its downstairs linear map belong to the same
selected countable graph route. Contact in the comparison field and descended
contact are separate outputs.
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

namespace PointTools
variable {c M μ} {d : K} (z : PointTools c M μ)

def Trace (c d : K) (M : Morse K) (μ : Star.Analytic Z k') : Prop :=
  let T := (germ c).paletteA5 M k'
  let U := (germ d).paletteA5 M k'
  let A := (Stokes.Configuration.family μ).family T
  let B := (Stokes.Configuration.family μ).family U
  ∃ x : (germ c).SingleTrace (germ d) M A B,
    (∃ l, Signed T U (A.actual x.f) (B.actual x.g) 13 l ∧ downstairs l = x.L) ∧
    Linked T U (A.actual x.f) (B.actual x.g) 13 x.L ∧
    Contact x.f x.g ∧ (germ c).ResidualContact (germ d) M

include z in
theorem single (r : (germ c).ReadPoint (germ d) M) : Trace c d M μ := by
  let T₀ := (germ c).paletteA5 M k'
  let T₁ := (germ d).paletteA5 M k'
  let G₀ := (Stokes.Configuration.family μ).family T₀
  let G₁ := (Stokes.Configuration.family μ).family T₁
  let C := Cubic.selected μ ((germ c).orderA5 M) T₀
  have test : Ordinary.Test C :=
    (Ordinary.test_iff C).mpr ((polynomial_iff μ ((germ c).orderA5 M) T₀).mp z.source)
  let H : (germ c).Selector (germ d) M G₀ G₁ :=
    (germ c).for_direct (germ d) M C T₁ test r z.packet
  let x := H.once z.chev z.nul r
  have h := x.retained_actual (W:=13) H.a H.b z.cos (arity_thirteen c M) (fun _ => z.odd)
  have hc : Contact x.f x.g :=
    Motion.Stokes.Configuration.A5.contact z.source T₁ z.even x.L x.hf x.hg (arity_thirteen c M) h.1
  exact ⟨x,h.2 (odd_rank c M).2.1,h.1,hc,H.descent z.chev z.nul r hc⟩

#print axioms Trace
#print axioms single
end PointTools
end HigherReconstruction.D5Contact.Formal.Geometry.First

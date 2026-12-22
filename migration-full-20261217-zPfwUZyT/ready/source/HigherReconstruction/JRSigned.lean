import HigherReconstruction.JOInput
import HigherReconstruction.HHAngularGraphDirect

/-!
# One polynomial ordinary Stokes chart: no interval or vertex theorem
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

open OneWidth Characteristic.Unfold
variable (D : Core (k':=k') k)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (h : Ordinary.Test C)
  (dr' : DR22 T C.labels (width (E.split M).normalized.residual))
  (r : E.ReadPoint F M)

include h in
/-- The entire cubic law now follows from polynomial Stokes on
the ordinary cut, without invoking DR on vertices or intervals. -/
theorem first_direct : (C.geometry.family T).A4 := by
  let i := (E.split M).normalized.residual
  exact C.program.pure_a4_of_mc (large i)
    (C.mc_direct ((Ordinary.test_iff C).mp h) (hW i))

def for_direct (a : Ordinary.Test C)
    (x : E.ReadPoint F M) (B : Core (k':=k') k) :
    E.Selector F M (C.geometry.family T) (C.geometry.family U) := by
  have s := E.first_direct M C a
  exact ⟨B.change,B.ex,B.crossing,B.unique,s,C.geometry.polarized_by_rank T U x.1 s⟩

#print axioms first_direct
#print axioms for_direct
include D ch nul r cos dr h in
/-- Once q is selected, return to its actual unary term, or its signed
downstairs map. The transfer is on *every* unrolled operation, not
just on the two vertices modulo components. -/
theorem track :
    let x := (E.for_direct F M C U h r D).once ch nul r
    let u := LaurentRoof.normalized x.L x.g
    (C.geometry.family U).A4 ∧
    (∀ g : MvPowerSeries (F.split M).normalized.residual k',
      Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame U.evenFrame x.L)
        (operations U ((C.geometry.family U).actual g) false) =
        operations T ((C.geometry.family T).actual (LaurentRoof.normalized x.L g)) false) ∧
    (u ∈ IsLocalRing.maximalIdeal (MvPowerSeries (E.split M).normalized.residual k')^3 ∧
      Polar.Contact u x.g ∧
      (T.Potential ((C.geometry.family T).actual u).m (-u) ∧
        T.Potential (Smith.adjust T.g ((C.geometry.family T).actual u).m) u) ∧
      (U.Potential ((C.geometry.family U).actual x.g).m (-x.g) ∧
        U.Potential (Smith.adjust U.g ((C.geometry.family U).actual x.g).m) x.g)) ∧
    Linked T U ((C.geometry.family T).actual x.f) ((C.geometry.family U).actual x.g)
      (width (E.split M).normalized.residual : ℤ) x.L ∧
    ((E.split M).normalized.o.isSome = true →
      ∃ l, Signed T U ((C.geometry.family T).actual x.f) ((C.geometry.family U).actual x.g)
        (width (E.split M).normalized.residual : ℤ) l ∧ downstairs l = x.L) := by
  let H := E.for_direct F M C U h r D
  let x := H.once ch nul r
  have b := C.geometry.second_law T U x.L H.a
  exact ⟨b,C.geometry.full_operation T U x.L,C.geometry.read_signs T U x.L x.hg,
    x.retained_actual H.a b cos (large (E.split M).normalized.residual) dr⟩


include U D ch nul r cos dr h dr' in
theorem from_direct : E.ResidualContact F M := by
  let i := (E.split M).normalized.residual
  let H := E.for_direct F M C U h r D
  let x := H.once ch nul r
  have linked := (E.track F M C U D ch nul cos dr h r).2.2.2.1
  exact H.descent ch nul r (C.direct_of_linked ((Ordinary.test_iff C).mp h) dr' U x.L x.hf x.hg (large i) linked)

#print axioms track
#print axioms from_direct
end Equation
end HigherReconstruction.ResidueDual.Node.Chart


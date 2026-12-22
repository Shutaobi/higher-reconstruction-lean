import HigherReconstruction.JOInput

/-!
# The chosen signed or even graph arrow computes the same target law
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

open OneWidth Characteristic.Unfold
variable (D : Core (k':=k') k)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (ext : DR214 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (dr' : DR22 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (d : (A.series (index (E.split M).normalized.residual) (hw (E.split M).normalized.residual)).DG (index (E.split M).normalized.residual))



variable (r : E.ReadPoint F M)
include D ch nul r cos dr ext d in
/-- Once q is selected, return to its actual unary term, or its signed
downstairs map. The transfer is on *every* unrolled operation, not
just on the two vertices modulo components. -/
theorem chosen :
    let x := (E.selector F M A U r ext d D).once ch nul r
    let u := LaurentRoof.normalized x.L x.g
    (A.geometry.family U).A4 ∧
    (∀ g : MvPowerSeries (F.split M).normalized.residual k',
      Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame U.evenFrame x.L)
        (operations U ((A.geometry.family U).actual g) false) =
        operations T ((A.geometry.family T).actual (LaurentRoof.normalized x.L g)) false) ∧
    (u ∈ IsLocalRing.maximalIdeal (MvPowerSeries (E.split M).normalized.residual k')^3 ∧
      Polar.Contact u x.g ∧
      (T.Potential ((A.geometry.family T).actual u).m (-u) ∧
        T.Potential (Smith.adjust T.g ((A.geometry.family T).actual u).m) u) ∧
      (U.Potential ((A.geometry.family U).actual x.g).m (-x.g) ∧
        U.Potential (Smith.adjust U.g ((A.geometry.family U).actual x.g).m) x.g)) ∧
    Linked T U ((A.geometry.family T).actual x.f) ((A.geometry.family U).actual x.g)
      (width (E.split M).normalized.residual : ℤ) x.L ∧
    ((E.split M).normalized.o.isSome = true →
      ∃ l, Signed T U ((A.geometry.family T).actual x.f) ((A.geometry.family U).actual x.g)
        (width (E.split M).normalized.residual : ℤ) l ∧ downstairs l = x.L) := by
  let H := E.selector F M A U r ext d D
  let x := H.once ch nul r
  have b := A.geometry.second_law T U x.L H.a
  exact ⟨b,A.geometry.full_operation T U x.L,A.geometry.read_signs T U x.L x.hg,
    x.retained_actual H.a b cos (large (E.split M).normalized.residual) dr⟩

include U D ch nul r cos dr ext dr' d in
theorem from_mixed : E.ResidualContact F M := by
  let i := (E.split M).normalized.residual
  let H := E.selector F M A U r ext d D
  let x := H.once ch nul r
  let Q := A.comparison (index i) (hw i) ext d
  have inj := (A.bijective (index i) (hw i) ext d dr').1
  have b := E.program_boundary F M A U (hw i) ext d (hW i) x
  have linked := (E.chosen F M A U D ch nul cos dr ext d r).2.2.2.1
  exact H.descent ch nul r (linked.read_contact Q inj b (large i) x.hf x.hg)

#print axioms chosen
#print axioms from_mixed
end Equation
end HigherReconstruction.ResidueDual.Node.Chart


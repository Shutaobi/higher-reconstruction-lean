import HigherReconstruction.PaperJoins.Sec033ActualRelativeStrictOriginalRouteFromFoldedKeller
import HigherReconstruction.PaperJoins.Sec033ActualOriginalSelectedRelativeGaugeRight
import HigherReconstruction.JOTransport
import HigherReconstruction.PeifferPureCFExtract
import HigherReconstruction.HHBarCharHExtCompare
import HigherReconstruction.HHBarSmithMarkedGraph

/-! Remark 3.3, on the original compatible primitive Koszul models.
The actual strict period-linear dg zigzag is the hypothesis; the number
of residual variables, the common second angular family, and the strictly
unital higher period-linear Taylor comparison are derived. The external
ports are precisely the polynomial CF law, the selected parity
minimal-model comparison (Keller/L-H), and the *relative* filtered
Dolgushev--Rogers component theorem on the actual completed native maps. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open NativeOddPhysicalRows31
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice.Indexed LinearRoof
open scoped Classical
variable {k I J K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (R : Palette k J)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200

include R in
theorem actualOriginalFixedPeriodKoszulZigzagRight33
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
    (ha : DiagonalMixed.Splits f a) (hb : DiagonalMixed.Splits g b) (da : Deep a) (db : Deep b)
    (d₀ : Bool) (U : ActualPeriodicDG33 (model a d₀))
    (V : ActualPeriodicDG33 (model b d₀))
    (hU : KoszulModel.NativeActualPeriodCompatible33 a d₀ U)
    (hV : KoszulModel.NativeActualPeriodCompatible33 b d₀ V)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d₀,U⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d₀,V⟩ : ActualPeriodMarkedObject33 k))
    (ku : FixedPeriodParityKellerInput33 k I J)
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K) :
    Fintype.card I=Fintype.card J ∧
      ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e g=f := by
  have rank := (da.compare db d₀ d₀ z.forgetPeriod).1
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o :=
    (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  let C := Cubic.selected A o P
  let D := C.geometry.family P
  let E := C.geometry.family R
  have e₀ : D.A4 := by
    apply Graph.Angular.Family.polarized_of_cubic_squares
    intro h hh
    exact selected_square seven large hh
  have e₁ : E.A4 := C.geometry.polarized_by_rank P R rank e₀
  let X := D.source f hf
  let Y := E.source g hg
  have sx : X.Square := D.square e₀ f
  have sy : Y.Square := E.square e₁ g
  obtain ⟨q,bal⟩ := X.actualRelativeStrictOriginalRoute33 Y sx sy ha hb da db
    (X.identities sx) (Y.identities sy) d₀ U V hU hV z ku
  exact ⟨rank,actualOriginalSelectedStrictRelativeRouteRight33 A o P R hw cf large hf hg dr d₀ q bal⟩

#print axioms actualOriginalFixedPeriodKoszulZigzagRight33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

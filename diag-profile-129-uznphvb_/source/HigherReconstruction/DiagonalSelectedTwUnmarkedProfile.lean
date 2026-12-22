import HigherReconstruction.DiagonalSelectedTwZigzagPalette
import HigherReconstruction.DiagonalSelectedTwArrowNames
import HigherReconstruction.HRFormsDegreeCall
import HigherReconstruction.HHBarCharHExtCompare

/-! The actual unmarked deep models at the one measured width.
The arrows may have different odd flags. Determine that flag and
the number of variables before transferring A4. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow.Stage.Shift.DR
open HigherReconstruction.DiagonalMixed HigherReconstruction.PointRecovery.Morita
universe z
variable {K : Type z} [Field K] [LinearOrder K]
  {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Star.Analytic K k} {o : Weight.Labels I}
  {T : Palette k I} (R : Palette k J)
  {f : MvPowerSeries I k} {g : MvPowerSeries J k}
  {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8000

include R in
theorem unmarked_profile {e' : Bool}
    (law : A5 A o T) (pr : Proute k) (cos : StrictPath k)
    (dr : FixedRoof.FilteredDR22 A o T (W:=3 * (Fintype.card I + 1) + 1) (by omega))
    (p : Splits f b) (q : Splits g c) (x : Deep b) (y : Deep c)
    (z : Zigzag (Characteristic.K.HExt.model b e) (Characteristic.K.HExt.model c e')) :
    Fintype.card I = Fintype.card J ∧ e = e' ∧ Polar.Contact f g := by
  obtain ⟨rank,parity⟩ := x.compare y e e' z
  refine ⟨rank,parity,?_⟩
  rw [← parity] at z
  have hw : 1 < 3 * (Fintype.card I + 1) + 1 := by omega
  obtain ⟨move,cmp⟩ := Reversal.two_uses (Proute.reversal pr)
  exact via_palette_zigzag R hw law move cmp
    (StrictPath.unary_eq cos) (FixedRoof.filtered_DR_angular hw dr) (by omega) rank p q x y z

#print axioms unmarked_profile
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end

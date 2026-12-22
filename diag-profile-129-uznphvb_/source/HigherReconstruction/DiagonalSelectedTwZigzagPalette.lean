import HigherReconstruction.DiagonalSelectedTwOnlyCross
import HigherReconstruction.DiagonalSelectedTwCrossContact

/-! # The two Koszul arrows at the measured width
Use the actual two deep split dg models, their comparison and a
single Stokes identity to produce exactly the input needed by the
selected contact theorem, keeping both palettes throughout. -/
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
  {T : Palette k I} (R : Palette k J) {W : ℕ}
  {f : MvPowerSeries I k} {g : MvPowerSeries J k}
  {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8000

include R in
theorem via_palette_zigzag (hw : 1 < W)
    (law : A5 A o T) (move : Crossing.{0,0} k) (cmp : Uniqueness.{0,0} k)
    (cos : Graph.COS41.{0,0} k)
    (dr : FixedRoof.AngularOnly A o T hw)
    (large : 3*((Fintype.card I : ℤ)+1) < (W:ℤ))
    (rank : Fintype.card I = Fintype.card J)
    (p : Splits f b) (q : Splits g c) (x : Deep b) (y : Deep c)
    (z : Zigzag (Characteristic.K.HExt.model b e) (Characteristic.K.HExt.model c e)) :
    Polar.Contact f g := by
  let C := Cubic.selected A o T
  have hW : 3 < W := by omega
  have h₀ : (C.geometry.family T).A4 := C.program.pure_a4_of_mc large (law.mc hW)
  have h₁ := C.geometry.polarized_by_rank T R rank h₀
  obtain ⟨u⟩ := (C.geometry.family T).cross_on_graphs (C.geometry.family R)
    h₀ h₁ p q x y z move cmp
  exact contact_of_palette R hw law cos dr large (x.cubic p) (y.cubic q) u

#print axioms via_palette_zigzag
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end

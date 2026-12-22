import HigherReconstruction.DiagonalSelectedTwOnlyCross
import HigherReconstruction.DiagonalSelectedTwCrossPiZero
import HigherReconstruction.DiagonalSelectedTwArrowNames
import HigherReconstruction.HHBarCharHExtCompare

/-! The same unmarked data as v133, with the manuscript's D–R π₀ input.
The actual paired path is produced by the selected crossing, not assumed. -/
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
open PolyComparison.Flow
open HigherReconstruction.DiagonalMixed HigherReconstruction.PointRecovery.Morita
universe z
variable {K : Type z} [Field K] [LinearOrder K]
  {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Star.Analytic K k} {o : Weight.Labels I}
  {T : Palette k I} (R : Palette k J)
  {f : MvPowerSeries I k} {g : MvPowerSeries J k}
  {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e e' : Bool}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8000

include R

theorem unmarked_profile_piZero
    (law : A5 A o T) (pr : Proute k) (cos : StrictPath k)
    (dr : DR22 T o (3 * (Fintype.card I + 1) + 1))
    (p : Splits f b) (q : Splits g c) (x : Deep b) (y : Deep c)
    (z : Zigzag (Characteristic.K.HExt.model b e) (Characteristic.K.HExt.model c e')) :
    Fintype.card I = Fintype.card J ∧ e = e' ∧ Polar.Contact f g := by
  obtain ⟨rank,parity⟩ := x.compare y e e' z
  refine ⟨rank,parity,?_⟩
  rw [← parity] at z
  let C := Cubic.selected A o T
  have hw : 1 < 3 * (Fintype.card I + 1) + 1 := by omega
  have hW : 3 < 3 * (Fintype.card I + 1) + 1 := by omega
  have large : 3 * ((Fintype.card I : ℤ) + 1) <
      ((3 * (Fintype.card I + 1) + 1 : ℕ) : ℤ) := by omega
  have h₀ : (C.geometry.family T).A4 := C.program.pure_a4_of_mc large (law.mc hW)
  have h₁ := C.geometry.polarized_by_rank T R rank h₀
  obtain ⟨move,cmp⟩ := Reversal.two_uses (Proute.reversal pr)
  obtain ⟨u⟩ := (C.geometry.family T).cross_on_graphs (C.geometry.family R)
    h₀ h₁ p q x y z move cmp
  exact contact_of_palette_piZero R hw law (StrictPath.unary_eq cos) dr large
    (x.cubic p) (y.cubic q) u

#print axioms unmarked_profile_piZero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end

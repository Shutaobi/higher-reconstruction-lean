import HigherReconstruction.DiagonalSelectedTwUnmarkedProfile
import HigherReconstruction.HHBarCharHExtPolarInput
import HigherReconstruction.HHBarCharHExtConclude

/-! From the original endomorphism zigzags, *not* a zigzag provided on the
already-reduced equations. Both reduced splittings are the actual ones
obtained from the same adapted columns. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open PointRecovery.Morita ContactDescent.Small.Bridge
open OddRoof OddRoof.DiscChart OddRoof.Taylor.Prism
open LaurentRoof.PolyComparison.Flow.Stage.Shift.DR
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
universe z
variable {k I J I' J' : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (X : Data k I J) (Y : Data k I' J')
  {K : Type z} [Field K] [LinearOrder K] {A : Star.Analytic K k}
  {o : Weight.Labels X.residual} {T : Palette k X.residual} (R : Palette k Y.residual)
  (law : A5 A o T) (pr : Proute k) (cos : StrictPath k)
  (dr : FixedRoof.FilteredDR22 A o T
    (W:=3 * (Fintype.card X.residual + 1) + 1) (by omega))
  (sq : X.o.isSome = true ∨ Y.o.isSome = true → ∃ a : k, a*a = -1)
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8000

include R law pr cos dr sq

theorem primitive_profile
    (z : Zigzag (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I))
      (X.blocks.primitive X.full_splits))
      (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I'))
      (Y.blocks.primitive Y.full_splits))) :
    Fintype.card X.residual = Fintype.card Y.residual ∧
      X.o.isSome = Y.o.isSome ∧ Contact X.h Y.h := by
  have x := X.layout.modelPrimitive (fun t => sq (.inl t)) X.ad X.full_splits
  have y := Y.layout.modelPrimitive (fun t => sq (.inr t)) Y.ad Y.full_splits
  exact unmarked_profile R law pr cos dr X.reduced_split Y.reduced_split
    X.reduced_deep Y.reduced_deep (x.trans (z.trans y.symm))

theorem corner_profile
    (z : Zigzag (X.blocks.ordinaryP X.ad (fun _ => false)).algebra
      (Y.blocks.ordinaryP Y.ad (fun _ => false)).algebra) :
    Fintype.card X.residual = Fintype.card Y.residual ∧
      X.o.isSome = Y.o.isSome ∧ Contact X.h Y.h := by
  have x := X.layout.modelCorner (fun t => sq (.inl t)) X.ad
  have y := Y.layout.modelCorner (fun t => sq (.inr t)) Y.ad
  exact unmarked_profile R law pr cos dr X.reduced_split Y.reduced_split
    X.reduced_deep Y.reduced_deep (x.trans (z.trans y.symm))

#print axioms primitive_profile
#print axioms corner_profile
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end

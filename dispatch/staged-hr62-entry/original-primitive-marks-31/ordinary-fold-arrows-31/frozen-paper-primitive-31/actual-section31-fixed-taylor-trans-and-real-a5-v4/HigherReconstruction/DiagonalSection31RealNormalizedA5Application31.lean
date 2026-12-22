import HigherReconstruction.HHAngularCFIntrinsicScalar
import HigherReconstruction.DiagonalSelectedComplexCall

/-! The exact fixed-order real coefficient statement needed by the
primitive-end call is the frozen normalized measured Eq. (7), read
in that call's original palette. No new analytic theorem is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary.Monomial
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
universe w
variable {h F I : Type} [Field h] [CharZero h] [Field F] [CharZero F] [LinearOrder F]
  [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]

omit [CharZero h] in
theorem originalSection31A5OfRealNormalizedInput31
    (D : Data h I J) (A : Star.Analytic F F)
    (e : Cross.Matrix.Intrinsic.NormalizedInput A (fixedLabels D.residual)) :
    Unsuspend.PropositionA5 A (fixedLabels D.residual) (D.ordered F) :=
  (Cross.Matrix.Intrinsic.proposition A (fixedLabels D.residual) (D.ordered F)
    Cross.Matrix.Intrinsic.preferred_order).mp e.2

#print axioms originalSection31A5OfRealNormalizedInput31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data

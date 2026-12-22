import HigherReconstruction.DiagonalBRTVNativeEndScalarBoundary21
import HigherReconstruction.DiagonalBRTVOrdinary

/-! At the very same original literal object, a null-homotopy of one
prescribed variable power kills that power on every native End class.
There is no assertion that the object admits those null-homotopies
without the finite tree hypotheses supplying them. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
private abbrev nativeEndVariablePowerTable21 (F : P k I) := (ordinary F).model.dg
local notation "L₀" => nativeEndVariablePowerTable21 F
local notation "φ₀" => algebraMap k (P k I)

open scoped Classical in
theorem literalVariablePowerBoundaryClass_zero21 (Q : Z2.Label F) (j : I) (m : ℕ)
    (h : ((L₀).hom Q Q).X (-1))
    (hh : Z2.raw (φ₀) (((L₀).hom Q Q).d (-1) h) =
      ((MvPowerSeries.X j : P k I)^m) • (1 : Matrix Q.down.size.idx Q.down.size.idx (P k I)))
    {n : ℤ} (z : (L₀).ZMap Q Q n) :
    cls ((L₀).hom Q Q) n
      (Z2.literalEndScalarBoundaryCycle21 (φ₀) ((MvPowerSeries.X j : P k I)^m) h hh z) = 0 :=
  Z2.literalEndScalarBoundaryClass_zero21 (φ₀) ((MvPowerSeries.X j : P k I)^m) h hh z

#print axioms literalVariablePowerBoundaryClass_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

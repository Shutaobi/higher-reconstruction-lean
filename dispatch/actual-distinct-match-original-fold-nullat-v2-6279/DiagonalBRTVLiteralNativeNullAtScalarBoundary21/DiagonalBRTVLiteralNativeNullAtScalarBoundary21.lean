import HigherReconstruction.DiagonalBRTVLiteralNativeScalarChartRead21
import HigherReconstruction.DiagonalBRTVTableDegreeMinusOneBoundary21
import HigherReconstruction.DiagonalTargetMaps

/-! Read a signed primitive from the given frozen NullAt on the
same native label. Nulls.cancel is evaluated at this probe's
closed identity, before changing to the literal chart. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar H idP)
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {F : P k I}

theorem probeNullAt_coordinatePrimitive21 (V : Probe (P k I) (AddMonoidAlgebra.single 1 F))
    (h : PointRecovery.NullAt V) (i : I) :
    ∃ u : Ar V V (-1), (H V V).d (-1) u = (MvPowerSeries.X i : P k I) • idP V := by
  let C := PointRecovery.Maps V V
  have e : (-1 : ℤ)+1 = 0 := rfl
  let z : (PointRecovery.Maps V V).X ((-1 : ℤ)+1) :=
    cast (congrArg C.X e.symm) (PointRecovery.idMap V)
  let N := PointRecovery.NullAt.nulls h V
  have h₀ : C.d 0 (PointRecovery.idMap V) = 0 := PointRecovery.closed_id V
  have hz : C.d ((-1 : ℤ)+1) z = 0 := h₀
  have hu := N.cancel i (-1) z
  rw [hz,map_zero,add_zero] at hu
  exact ⟨N.H i (-1) z,hu⟩

theorem literalNativeCoordinateMinusOne_of_nullAt21 (Q : Label F)
    (h : PointRecovery.NullAt (castProbe Q)) (i : I) :
    (literal (algebraMap k (P k I)) F).dg.DegreeMinusOneBoundary21 Q
      ((literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q).val := by
  let φ := algebraMap k (P k I)
  let V := castProbe Q
  let C := chart φ F
  let a : P k I := MvPowerSeries.X i
  obtain ⟨u,hu⟩ := probeNullAt_coordinatePrimitive21 V h i
  have hr : ((literalNativeStrictScalar21 φ F a).z Q).val = C.e Q Q 0 (a • idP V) :=
    literalNativeStrictScalar_chartModelId21 φ F a Q
  refine ⟨C.e Q Q (-1) u,?_⟩
  calc
    _ = C.e Q Q 0 ((H V V).d (-1) u) := C.on_d u
    _ = C.e Q Q 0 (a • idP V) := congrArg (C.e Q Q 0) hu
    _ = _ := hr.symm

#print axioms probeNullAt_coordinatePrimitive21
#print axioms literalNativeCoordinateMinusOne_of_nullAt21
end HigherReconstruction.PointRecovery.Morita.Z2
end

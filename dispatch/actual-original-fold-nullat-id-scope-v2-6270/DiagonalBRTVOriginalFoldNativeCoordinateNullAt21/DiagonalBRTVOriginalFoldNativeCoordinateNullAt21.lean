import HigherReconstruction.DiagonalBRTVLiteralNativeScalarMinusOneReflect21
import HigherReconstruction.DiagonalBRTVCoordinates
import HigherReconstruction.DiagonalTargetScalar

/-! Re-express the same signed primitive on the original framed
probe, not just on the parity presentation, and build the frozen
NullAt certificate from these actual primitives. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar H idP)
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]

theorem originalFoldNativeScalarMinusOne_reflect21 (φ : k →+* A) (F a : A)
    (V : Probe A (AddMonoidAlgebra.single 1 F))
    (h : (literal φ F).dg.DegreeMinusOneBoundary21 (ULift.up (fold V))
      ((literalNativeStrictScalar21 φ F a).z (ULift.up (fold V))).val) :
    ∃ u : Ar V V (-1), (H V V).d (-1) u = a • idP V := by
  let Q : Label F := ULift.up (fold V)
  let W := castProbe Q
  let J (n : ℤ) : Ar V V n ≃ₗ[A] Ar W W n := replaceAr V V n
  obtain ⟨w,hw⟩ := literalNativeScalarMinusOne_reflect21 φ F a Q h
  let u : Ar V V (-1) := (J (-1)).symm w
  have hJ : J (-1) u = w := (J (-1)).apply_symm_apply w
  have hcomm : (H W W).d (-1) (J (-1) u) = J 0 ((H V V).d (-1) u) :=
    change_d u
  have hid : J 0 (a • idP V) = a • idP W := by
    calc
      _ = a • J 0 (idP V) := (J 0).map_smul a (idP V)
      _ = _ := congrArg (fun v : Ar W W 0 => a • v) (change_id V)
  refine ⟨u,(J 0).injective ?_⟩
  calc
    _ = (H W W).d (-1) (J (-1) u) := hcomm.symm
    _ = (H W W).d (-1) w := congrArg ((H W W).d (-1)) hJ
    _ = a • idP W := hw
    _ = _ := hid.symm

section Coordinates
variable {I : Type v} {F : P k I}

theorem coordinatePrimitives_nullAt21 (V : Probe (P k I) (AddMonoidAlgebra.single 1 F))
    (h : ∀ i : I, ∃ u : Ar V V (-1), (H V V).d (-1) u = (MvPowerSeries.X i : P k I) • idP V) :
    PointRecovery.NullAt V := by
  intro i
  obtain ⟨u,hu⟩ := h i
  refine ⟨⟨u.val,fun n x hx => ?_,PointRecovery.kills_apply u hu⟩⟩
  rw [sub_eq_add_neg]
  exact u.property n x hx

theorem literalNativeCoordinateMinusOne_nullAt21 (Q : Label F)
    (h : ∀ i : I, (literal (algebraMap k (P k I)) F).dg.DegreeMinusOneBoundary21 Q
      ((literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q).val) :
    PointRecovery.NullAt (castProbe Q) :=
  coordinatePrimitives_nullAt21 (castProbe Q) (fun i =>
    literalNativeScalarMinusOne_reflect21 (algebraMap k (P k I)) F (MvPowerSeries.X i) Q (h i))

theorem originalFoldNativeCoordinateMinusOne_nullAt21
    (V : Probe (P k I) (AddMonoidAlgebra.single 1 F))
    (h : ∀ i : I, (literal (algebraMap k (P k I)) F).dg.DegreeMinusOneBoundary21 (ULift.up (fold V))
      ((literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z
        (ULift.up (fold V))).val) :
    PointRecovery.NullAt V :=
  coordinatePrimitives_nullAt21 V (fun i =>
    originalFoldNativeScalarMinusOne_reflect21 (algebraMap k (P k I)) F (MvPowerSeries.X i) V (h i))

#print axioms coordinatePrimitives_nullAt21
#print axioms literalNativeCoordinateMinusOne_nullAt21
#print axioms originalFoldNativeCoordinateMinusOne_nullAt21
end Coordinates

#print axioms originalFoldNativeScalarMinusOne_reflect21
end HigherReconstruction.PointRecovery.Morita.Z2
end

import HigherReconstruction.DiagonalBRTVNativeKbSignedShiftOne31
import HigherReconstruction.DiagonalBRTVNativeQPerfShiftOne31

/-! The exact signed [1] on the original native K^b passes through the
actual K^b→qAc→qPerf. Both comparisons are equations of the original
functors; no arbitrary equivalence or triangulated structure is fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u

theorem actualNativeKbShiftOne_kbToDerived31 (R : Type u) [CommRing R] :
    actualNativeKbShiftOne31 R ⋙ kbToDerived R =
      kbToDerived R ⋙ nativeShiftDerivedFunctor31 R 1 := by
  apply CategoryTheory.Quotient.lift_unique' (homotopyRel R)
  calc
    _ = (chainToKb R ⋙ actualNativeKbShiftOne31 R) ⋙ kbToDerived R :=
      (Functor.assoc _ _ _).symm
    _ = nativeShiftBoundedFunctor31 R 1 ⋙ qAc R := by
      rw [actualNativeKbShiftOne_fac31, Functor.assoc, chainToKb_kbToDerived]
    _ = qAc R ⋙ nativeShiftDerivedFunctor31 R 1 :=
      (qAc_lift_fac (nativeShiftBoundedFunctor31 R 1 ⋙ qAc R) (nativeShiftDerived_inverts31 1)).symm
    _ = _ := by rw [← Functor.assoc, chainToKb_kbToDerived]

theorem actualNativeKbShiftOne_toSecond31 (R : Type u) [CommRing R] :
    actualNativeKbShiftOne31 R ⋙ (kbToDerived R ⋙ qPerf31 R) =
      (kbToDerived R ⋙ qPerf31 R) ⋙ actualNativeQPerfShiftOne31 R := by
  calc
    _ = (actualNativeKbShiftOne31 R ⋙ kbToDerived R) ⋙ qPerf31 R :=
      (Functor.assoc _ _ _).symm
    _ = (kbToDerived R ⋙ nativeShiftDerivedFunctor31 R 1) ⋙ qPerf31 R := by
      rw [actualNativeKbShiftOne_kbToDerived31]
    _ = kbToDerived R ⋙ (nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R) := Functor.assoc _ _ _
    _ = kbToDerived R ⋙ (qPerf31 R ⋙ actualNativeQPerfShiftOne31 R) :=
      congrArg (fun F : FirstDerived R ⥤ SecondDerived31 R => kbToDerived R ⋙ F)
        (actualNativeQPerfShiftOne_fac31 R).symm
    _ = _ := (Functor.assoc _ _ _).symm

#print axioms actualNativeKbShiftOne_kbToDerived31
#print axioms actualNativeKbShiftOne_toSecond31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end

import HigherReconstruction.DiagonalBRTVNativeKbShiftMkCore31
import HigherReconstruction.DiagonalBRTVNativeKbQPerfShiftOneCoherence31

/-! The actual Mathlib shift structure on the original K^b. Its
shift by one is precisely the one used in the marked qAc–qPerf
comparison. No distinguished triangles are asserted by this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable (R : Type u) [CommRing R]

def actualNativeKbHasShift31 : HasShift (Kbounded R) ℤ :=
  @CategoryTheory.hasShiftMk (Kbounded R) ℤ _ _ (actualNativeKbShiftMkCore31 R)

abbrev actualNativeKbInstalledShiftFunctor31 (r : ℤ) : Kbounded R ⥤ Kbounded R :=
  @CategoryTheory.shiftFunctor (Kbounded R) ℤ _ _ (actualNativeKbHasShift31 R) r

theorem actualNativeKbInstalledShiftFunctor_eq31 (r : ℤ) :
    actualNativeKbInstalledShiftFunctor31 R r = actualNativeKbIntegralShift31 R r := rfl

theorem actualNativeKbInstalledShiftFunctor_one31 :
    actualNativeKbInstalledShiftFunctor31 R 1 = actualNativeKbShiftOne31 R :=
  (actualNativeKbInstalledShiftFunctor_eq31 R 1).trans (actualNativeKbIntegralShift_one31 R)

theorem actualNativeKbInstalledShiftFunctor_one_toSecond31 :
    actualNativeKbInstalledShiftFunctor31 R 1 ⋙ (kbToDerived R ⋙ qPerf31 R) =
      (kbToDerived R ⋙ qPerf31 R) ⋙ actualNativeQPerfShiftOne31 R :=
  (congrArg (fun V : Kbounded R ⥤ Kbounded R => V ⋙ (kbToDerived R ⋙ qPerf31 R))
    (actualNativeKbInstalledShiftFunctor_one31 R)).trans (actualNativeKbShiftOne_toSecond31 R)

#print axioms actualNativeKbHasShift31
#print axioms actualNativeKbInstalledShiftFunctor_eq31
#print axioms actualNativeKbInstalledShiftFunctor_one31
#print axioms actualNativeKbInstalledShiftFunctor_one_toSecond31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end

import HigherReconstruction.DiagonalBRTVNativeIntegralHomotopyShift31
import HigherReconstruction.DiagonalBRTVNativeKbSignedShiftOne31

/-! The literal integral shifts descend on the same native homotopy
quotient. The [1] case is identified with the accepted [1], keeping
the shift used in the supplied-W comparison unchanged. No coherent
integer action or triangulated structure is claimed yet. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeKbIntegralShift_respects31 {A B : BoundedCoh R}
    (r : ℤ) {f g : A ⟶ B} (h : homotopyRel R f g) :
    (nativeShiftBoundedFunctor31 R r ⋙ chainToKb R).map f =
      (nativeShiftBoundedFunctor31 R r ⋙ chainToKb R).map g :=
  (chainToKb_map_eq_iff ((nativeShiftBoundedFunctor31 R r).map f)
    ((nativeShiftBoundedFunctor31 R r).map g)).mpr (actualNativeHomotopy_integralShift31 f g r h)

def actualNativeKbIntegralShift31 (R : Type u) [CommRing R] (r : ℤ) :
    Kbounded R ⥤ Kbounded R :=
  CategoryTheory.Quotient.lift (homotopyRel R)
    (nativeShiftBoundedFunctor31 R r ⋙ chainToKb R)
    (fun _ _ _ _ h => actualNativeKbIntegralShift_respects31 r h)

theorem actualNativeKbIntegralShift_fac31 (R : Type u) [CommRing R] (r : ℤ) :
    chainToKb R ⋙ actualNativeKbIntegralShift31 R r =
      nativeShiftBoundedFunctor31 R r ⋙ chainToKb R :=
  CategoryTheory.Quotient.lift_spec (homotopyRel R)
    (nativeShiftBoundedFunctor31 R r ⋙ chainToKb R)
    (fun _ _ _ _ h => actualNativeKbIntegralShift_respects31 r h)

theorem actualNativeKbIntegralShift_one31 (R : Type u) [CommRing R] :
    actualNativeKbIntegralShift31 R 1 = actualNativeKbShiftOne31 R := by
  apply CategoryTheory.Quotient.lift_unique' (homotopyRel R)
  exact (actualNativeKbIntegralShift_fac31 R 1).trans (actualNativeKbShiftOne_fac31 R).symm

#print axioms actualNativeKbIntegralShift31
#print axioms actualNativeKbIntegralShift_fac31
#print axioms actualNativeKbIntegralShift_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end

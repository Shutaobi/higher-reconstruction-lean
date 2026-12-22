import HigherReconstruction.DiagonalBRTVNativeKbHasShift31
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31
import Mathlib.CategoryTheory.Triangulated.Basic

/-! The actual standard triangle value of the original native bounded
chain arrow in its original K^b. Its arrows are Q f, Q i, and Q p,
where i is the original cone inclusion and p is the positive source
projection to the signed shift. This file assigns no distinguished
class and asserts no triangulated axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u

abbrev ActualNativeKbTriangle31 (R : Type u) [CommRing R] :=
  @CategoryTheory.Pretriangulated.Triangle (Kbounded R) _ (actualNativeKbHasShift31 R)

variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

def actualNativeKbStandardTriangle31 (f : A ⟶ B) : ActualNativeKbTriangle31 R := by
  letI := actualNativeKbHasShift31 R
  exact {
    obj₁ := (chainToKb R).obj A
    obj₂ := (chainToKb R).obj B
    obj₃ := (chainToKb R).obj (chainCone31 f)
    mor₁ := (chainToKb R).map f
    mor₂ := (chainToKb R).map (actualNativeChainConeTargetInclusion31 f)
    mor₃ := (chainToKb R).map (actualNativeChainConeSourceProjection31 f) }

theorem actualNativeKbStandardTriangle_objects31 (f : A ⟶ B) :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbStandardTriangle31 f).obj₁ = (chainToKb R).obj A ∧
      (actualNativeKbStandardTriangle31 f).obj₂ = (chainToKb R).obj B ∧
      (actualNativeKbStandardTriangle31 f).obj₃ = (chainToKb R).obj (chainCone31 f) :=
  ⟨rfl,rfl,rfl⟩

theorem actualNativeKbStandardTriangle_shiftedObj31 (f : A ⟶ B) :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbInstalledShiftFunctor31 R 1).obj (actualNativeKbStandardTriangle31 f).obj₁ =
      (chainToKb R).obj (nativeShift31 A 1) := rfl

theorem actualNativeKbStandardTriangle_first31 (f : A ⟶ B) :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbStandardTriangle31 f).mor₁ = (chainToKb R).map f := rfl

theorem actualNativeKbStandardTriangle_second31 (f : A ⟶ B) :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbStandardTriangle31 f).mor₂ =
      (chainToKb R).map (actualNativeChainConeTargetInclusion31 f) := rfl

theorem actualNativeKbStandardTriangle_third31 (f : A ⟶ B) :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbStandardTriangle31 f).mor₃ =
      (chainToKb R).map (actualNativeChainConeSourceProjection31 f) := rfl

#print axioms actualNativeKbStandardTriangle31
#print axioms actualNativeKbStandardTriangle_objects31
#print axioms actualNativeKbStandardTriangle_shiftedObj31
#print axioms actualNativeKbStandardTriangle_first31
#print axioms actualNativeKbStandardTriangle_second31
#print axioms actualNativeKbStandardTriangle_third31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end

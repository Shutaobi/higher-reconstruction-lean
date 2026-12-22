import HigherReconstruction.DiagonalBRTVNativeCompositionConeEquiv31
import HigherReconstruction.DiagonalBRTVNativeTargetInConeRotation31
import HigherReconstruction.DiagonalBRTVNativeShiftOneReflectsPerfect31
import HigherReconstruction.DiagonalBRTVNativePerfectConeClosure31

/-! Two-out-of-three in real native cone triangles, and then for the
literal perfect-cone denominators under composition. Every cone here
is the originally defined native mapping cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}

theorem nativePerfectK_source_of_target_cone31 (f : A ⟶ B)
    (hB : nativePerfectK31 R B) (hCone : nativePerfectK31 R (chainCone31 f)) :
    nativePerfectK31 R A := by
  have hj := nativePerfectK31_chainCone_of_perfect31 (chainConeTargetIn31 f) hB hCone
  exact (nativePerfectK_shiftOne_iff31 A).mp
    ((nativePerfectK31_iff_of_derivedIso (nativeTargetInConeIsoShift31 f)).mp hj)

theorem nativePerfectK_target_of_source_cone31 (f : A ⟶ B)
    (hA : nativePerfectK31 R A) (hCone : nativePerfectK31 R (chainCone31 f)) :
    nativePerfectK31 R B := by
  let j := chainConeTargetIn31 f
  have hj : nativePerfectK31 R (chainCone31 j) :=
    (nativePerfectK31_iff_of_derivedIso (nativeTargetInConeIsoShift31 f)).mpr
      ((nativePerfectK_shiftOne_iff31 A).mpr hA)
  have hk := nativePerfectK31_chainCone_of_perfect31 (chainConeTargetIn31 j) hCone hj
  exact (nativePerfectK_shiftOne_iff31 B).mp
    ((nativePerfectK31_iff_of_derivedIso (nativeTargetInConeIsoShift31 j)).mp hk)

theorem nativePerfectCone_comp31 (f : A ⟶ B) (g : B ⟶ C)
    (hf : (perfectCone31 R) f) (hg : (perfectCone31 R) g) : (perfectCone31 R) (f ≫ g) := by
  have hu : nativePerfectK31 R (chainCone31 (nativeCompositionConeMap31 f g)) :=
    (nativePerfectK31_iff_of_derivedIso (nativeCompositionConeIso31 f g)).mpr hg
  exact nativePerfectK_target_of_source_cone31 (nativeCompositionConeMap31 f g) hf hu

theorem nativePerfectCone_of_left_comp31 (f : A ⟶ B) (g : B ⟶ C)
    (hf : (perfectCone31 R) f) (hfg : (perfectCone31 R) (f ≫ g)) : (perfectCone31 R) g :=
  (nativePerfectK31_iff_of_derivedIso (nativeCompositionConeIso31 f g)).mp
    (nativePerfectK31_chainCone_of_perfect31 (nativeCompositionConeMap31 f g) hf hfg)

theorem nativePerfectCone_of_comp_right31 (f : A ⟶ B) (g : B ⟶ C)
    (hfg : (perfectCone31 R) (f ≫ g)) (hg : (perfectCone31 R) g) : (perfectCone31 R) f :=
  nativePerfectK_source_of_target_cone31 (nativeCompositionConeMap31 f g) hfg
    ((nativePerfectK31_iff_of_derivedIso (nativeCompositionConeIso31 f g)).mpr hg)

#print axioms nativePerfectK_source_of_target_cone31
#print axioms nativePerfectK_target_of_source_cone31
#print axioms nativePerfectCone_comp31
#print axioms nativePerfectCone_of_left_comp31
#print axioms nativePerfectCone_of_comp_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end

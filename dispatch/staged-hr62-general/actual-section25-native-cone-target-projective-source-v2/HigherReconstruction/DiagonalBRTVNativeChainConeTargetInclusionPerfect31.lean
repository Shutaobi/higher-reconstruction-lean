import HigherReconstruction.DiagonalBRTVNativeClosedConeSubtypeCongr31
import HigherReconstruction.DiagonalBRTVNativeConeTargetInCancellation31
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31

/-! The previously certified cancellation of the double cone is applied
to the identical bounded category arrow. A projective source of f
therefore makes the literal target inclusion a qPerf denominator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeTargetDouble_eq31 {A B : BoundedCoh R} (f : A ⟶ B) :
    chainCone31 (actualNativeChainConeTargetInclusion31 f) =
      NativeCone31.targetInCone31 (ofChain (A:=A) (B:=B) f).val
        (ofChain (A:=A) (B:=B) f).property := by
  let C : BoundedCoh R := chainCone31 f
  let v := ofChain (A:=A) (B:=B) f
  let d : {g : Homogeneous B C 0 // delta 0 g = 0} :=
    ofChain (A:=B) (B:=C) (actualNativeChainConeTargetInclusion31 f)
  let c : {g : Homogeneous B C 0 // delta 0 g = 0} :=
    ⟨NativeCone31.targetIn v.val v.property, NativeCone31.targetIn_closed v.val v.property⟩
  have h : d = c := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    rfl
  have hC : NativeCone31.cone d.val d.property = NativeCone31.cone c.val c.property :=
    nativeClosedCone_eq_of_subtype_eq31 (X:=B) (Y:=C) d c h
  change NativeCone31.cone d.val d.property = NativeCone31.cone c.val c.property
  exact hC

theorem actualNativeChainConeTargetInclusion_perfect31 {A B : BoundedCoh R}
    (f : A ⟶ B) (hA : NativeBoundedProjective31 A) :
    (perfectCone31 R) (actualNativeChainConeTargetInclusion31 f) := by
  let u := ofChain (A:=A) (B:=B) f
  let C := NativeCone31.targetInCone31 u.val u.property
  let p : C ⟶ shiftOne31 A := NativeCone31.targetInCone31_project u.val u.property
  have hp : (quasiIso R) p := NativeCone31.targetInCone31_project_quasi u.val u.property
  letI : IsIso ((qAc R).map p) := qAc_inverts p hp
  change FirstDerivedPerfect31 ((qAc R).obj (chainCone31 (actualNativeChainConeTargetInclusion31 f)))
  exact ⟨shiftOne31 A, shiftOne31_projective hA, ⟨
    (asIso ((qAc R).map p)).symm ≪≫
      (qAc R).mapIso (eqToIso (actualNativeChainConeTargetDouble_eq31 f).symm)⟩⟩

theorem actualNativeChainConeTargetInclusion_qPerfIso31 {A B : BoundedCoh R}
    (f : A ⟶ B) (hA : NativeBoundedProjective31 A) :
    IsIso ((qPerf31 R).map ((qAc R).map (actualNativeChainConeTargetInclusion31 f))) :=
  qPerf31_inverts_native (actualNativeChainConeTargetInclusion31 f)
    (actualNativeChainConeTargetInclusion_perfect31 f hA)

#print axioms actualNativeChainConeTargetDouble_eq31
#print axioms actualNativeChainConeTargetInclusion_perfect31
#print axioms actualNativeChainConeTargetInclusion_qPerfIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end

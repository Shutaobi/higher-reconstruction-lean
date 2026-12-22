import D5GeoKMW4NativeClosedAmbientPushout
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
The Scheme form of the same actual native W4 closed base change.
This uses the standard Γ–Spec adjunction, not any extra mathematical
hypothesis or an ad hoc global chart model. The exact pinned
GammaSpecAdjunction object is a build prerequisite, not verified as
available in the two currently checked PC overlays. This local pullback
still does not embed the affine ambient into the original projective X_c.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem w4NativeClosedAmbientSchemePullback :
    IsPullback (w4NativeClosedAmbientMap c i) (Spec.map (CommRingCat.ofHom (w4PivotNative c i)))
      (Spec.map (CommRingCat.ofHom (w4NativeAmbientBaseChange c i)))
      (Spec.map (CommRingCat.ofHom (ambientToE4 K))) := by
  letI : PreservesLimitsOfSize.{0, 0} Scheme.Spec :=
    ΓSpec.adjunction.rightAdjoint_preservesLimits
  exact (w4NativeClosedAmbientCategoricalPushout c i).op.map Scheme.Spec

#print axioms w4NativeClosedAmbientSchemePullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end

import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
This single bridge uses the library proved Γ–Spec adjunction,
without importing a global scheme pullback API or assuming that
a separately presented scheme is the fiber product.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u

theorem nativeSpec_of_ring_pushout {R A B S : CommRingCat.{u}}
    {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ S} {b : B ⟶ S}
    (h : IsPushout f g a b) :
    IsPullback (Spec.map b) (Spec.map a) (Spec.map g) (Spec.map f) := by
  letI : PreservesLimits (Scheme.Spec (u := u)) := ΓSpec.adjunction.rightAdjoint_preservesLimits
  exact IsPullback.map Scheme.Spec h.op

#print axioms nativeSpec_of_ring_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout

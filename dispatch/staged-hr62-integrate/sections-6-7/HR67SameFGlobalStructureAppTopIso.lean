import HigherReconstruction.HR67SameFGlobalStructureNormal

/-! The proved scalar map on the actual global structure ring makes
the top component of the same contraction an isomorphism. This is
the exact top-unit input for the marked global O-summand; no chosen
bundle, higher pushforward, or derived equivalence is inferred. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Height

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R]
variable (f : X ⟶ Spec R) (η : Spec (NativeSameFFractionRing R) ⟶ X)
variable (hη : η ≫ f = Spec.map (nativeSameFFractionMap R))
variable (normal : Normal R)
variable (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
    nativeSameFGlobalStructureAlgebra f
  Module.Finite R (NativeSameFGlobalSectionRing X))
variable (generic : Function.Injective η.appTop.hom)

include hη normal finite generic in
theorem nativeSameFGlobalStructureAppTop_isIso : IsIso f.appTop := by
  let H : R ≅ NativeSameFGlobalSectionRing X :=
    (nativeSameFGlobalStructureEquiv f η hη normal finite generic).toCommRingCatIso
  have h : H.hom = (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact nativeSameFGlobalStructureEquiv_read f η hη normal finite generic r
  have hf : (Scheme.ΓSpecIso R).hom ≫ H.hom = f.appTop := by
    rw [h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← hf]
  infer_instance

#print axioms nativeSameFGlobalStructureAppTop_isIso
end HigherReconstruction.D5ActualAffine
end

import D5ActualPublishedCompletedStructureScalarHartogs

/-! The checked scalar identity on the independent original completed
model implies that its actual appTop (not just some structure ring
homomorphism) is an isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedAppTop_isIso :
    IsIso (publishedIndependentCompletedContraction K c i hi).appTop := by
  let X := publishedIndependentCompleted K c i hi
  let R := CommRingCat.of (Local.BaseRing c)
  let q : X ⟶ Spec R := publishedIndependentCompletedContraction K c i hi
  let H : R ≅ X.presheaf.obj (op (⊤ : X.Opens)) :=
    (nativeD5PublishedCompletedScalarGamma_ringEquiv K c i hi).toCommRingCatIso
  have h : H.hom = (Scheme.ΓSpecIso R).inv ≫ q.appTop := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact nativeD5PublishedCompletedScalarGamma_ringEquiv_reads K c i hi r
  have hq : (Scheme.ΓSpecIso R).hom ≫ H.hom = q.appTop := by
    rw [h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change IsIso q.appTop
  rw [← hq]
  infer_instance

#print axioms nativeD5PublishedCompletedAppTop_isIso
end HigherReconstruction.D5ActualAffine
end

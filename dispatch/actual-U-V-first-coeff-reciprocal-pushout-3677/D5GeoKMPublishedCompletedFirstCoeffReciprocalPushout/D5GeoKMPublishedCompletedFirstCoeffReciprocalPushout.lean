import D5GeoKMPublishedOriginalFirstCoeffReciprocal
import D5GeoKMOriginalPushoutDiagramIso

/-! The reciprocal of the two completed coefficient overlaps, obtained
as the actual pushout of the verified original old-coordinate equivalence.
Both legs are fixed by the canonical choice. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedCompletedFirstCommon
open HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso

universe u
variable {K : Type u} [Field K]

private theorem completedFirstCoeff_reciprocal_top :
    CommRingCat.ofHom (publishedOldVFirstCoeffSurface K) ≫
        (publishedOldFirstCoeffReciprocal K).symm.toCommRingCatIso.hom =
      (Iso.refl (CommRingCat.of (HROriginalWireBase.Surface K))).hom ≫
        CommRingCat.ofHom (publishedOldUFirstCoeffSurface K) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (publishedOldFirstCoeffReciprocal K).symm (publishedOldVFirstCoeffSurface K a) =
    publishedOldUFirstCoeffSurface K a
  exact (RingEquiv.symm_apply_eq _).2 (publishedOldFirstCoeffReciprocal_wire K a).symm

variable [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def publishedCompletedFirstCoeffReciprocal :
    CommRingCat.of (Overlap (actual c i)) ≅ CommRingCat.of (Overlap (actual c i).rev) :=
  originalPushoutDiagramIso (publishedCompletedVFirstCoeff_isPushout_overWire c i)
    (publishedCompletedUFirstCoeff_isPushout_overWire c i)
    (Iso.refl _) (publishedOldFirstCoeffReciprocal K).symm.toCommRingCatIso (Iso.refl _)
    completedFirstCoeff_reciprocal_top ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem publishedCompletedFirstCoeffReciprocal_old (a : PublishedOldVFirstCoeffOpen K) :
    (publishedCompletedFirstCoeffReciprocal c i).hom.hom (publishedCompletedVFirstCoeffFromOld c i a) =
      publishedCompletedUFirstCoeffFromOld c i ((publishedOldFirstCoeffReciprocal K).symm a) :=
  congrArg (fun q : CommRingCat.of (PublishedOldVFirstCoeffOpen K) ⟶
      CommRingCat.of (Overlap (actual c i).rev) => q.hom a)
    (originalPushoutDiagramIso_left (publishedCompletedVFirstCoeff_isPushout_overWire c i)
      (publishedCompletedUFirstCoeff_isPushout_overWire c i)
      (Iso.refl _) (publishedOldFirstCoeffReciprocal K).symm.toCommRingCatIso (Iso.refl _)
      completedFirstCoeff_reciprocal_top ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem publishedCompletedFirstCoeffReciprocal_base (a : Local.BaseRing c) :
    (publishedCompletedFirstCoeffReciprocal c i).hom.hom (publishedCompletedVFirstCoeffBase c i a) =
      publishedCompletedUFirstCoeffBase c i a :=
  congrArg (fun q : CommRingCat.of (Local.BaseRing c) ⟶
      CommRingCat.of (Overlap (actual c i).rev) => q.hom a)
    (originalPushoutDiagramIso_right (publishedCompletedVFirstCoeff_isPushout_overWire c i)
      (publishedCompletedUFirstCoeff_isPushout_overWire c i)
      (Iso.refl _) (publishedOldFirstCoeffReciprocal K).symm.toCommRingCatIso (Iso.refl _)
      completedFirstCoeff_reciprocal_top ((Category.comp_id _).trans (Category.id_comp _).symm))

#print axioms publishedCompletedFirstCoeffReciprocal_old
#print axioms publishedCompletedFirstCoeffReciprocal_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates

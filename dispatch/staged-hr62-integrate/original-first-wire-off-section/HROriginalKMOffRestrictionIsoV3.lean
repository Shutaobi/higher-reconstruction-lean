import HROriginalKMOffRestrictedCoverSnd
import Mathlib.AlgebraicGeometry.Restrict

/-! The actual inverse-image restriction of a scheme morphism is
an isomorphism when its target open is covered by literal lower
opens over which the complete square has identity projection. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictionIso
open HROriginalKMOffRestrictedCover HROriginalKMOffRestrictedCoverSnd HROriginalKMOffOpenIdentityGlue
universe u v
variable {X B : Scheme.{u}} {I : Type v}
variable (p : X ⟶ B) (U : B.Opens) (W : I → Scheme.{u}) (j : ∀ i, W i ⟶ B)
variable (hj : ∀ i, IsOpenImmersion (j i))
variable (hc : ∀ x : U, U.ι.base x ∈ ⋃ i, Set.range (j i).base)
variable (s : ∀ i, W i ⟶ X) (hs : ∀ i, IsPullback (s i) (𝟙 _) p (j i))

include hc

private theorem cover_off_ranges (x : U) :
    ∃ i, U.ι.base x ∈ Set.range (j i).base :=
  Set.mem_iUnion.mp (hc x)

private def cover_off : Scheme.OpenCover.{v} (U : Scheme.{u}) :=
  relativeCutOpenCover U.ι W j hj (cover_off_ranges U W j hc)

private def cover_off_local (i : (cover_off U W j hj hc).I₀) :
    (cover_off U W j hj hc).X i ⟶ X :=
  relativeCutOpenCover_snd U.ι W j hj (cover_off_ranges U W j hc) i ≫ s i

include hs in
private theorem cover_off_local_isPullback (i : (cover_off U W j hj hc).I₀) :
    IsPullback (cover_off_local U W j hj hc s i) (𝟙 _) p ((cover_off U W j hj hc).f i ≫ U.ι) := by
  have h : (cover_off U W j hj hc).f i ≫ U.ι =
      relativeCutOpenCover_snd U.ι W j hj (cover_off_ranges U W j hc) i ≫ j i :=
    relativeCutOpenCover_snd_commutes U.ι W j hj (cover_off_ranges U W j hc) i
  rw [h]
  exact identityPullback_precomp (hs i) (relativeCutOpenCover_snd U.ι W j hj (cover_off_ranges U W j hc) i)

include hj hs in
theorem actualRestrictionIso_of_covered_principal_squares :
    IsIso (p ∣_ U) := by
  let C := cover_off U W j hj hc
  let m := cover_off_local U W j hj hc s
  let hm := cover_off_local_isPullback p U W j hj hc s hs
  have h := glueLocalIdentity_isPullback C p U.ι m hm
  let e := h.isoPullback
  have he : e.inv = pullback.snd p U.ι := by
    calc
      _ = e.inv ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = e.inv ≫ (e.hom ≫ pullback.snd p U.ι) := by rw [h.isoPullback_hom_snd]
      _ = _ := Iso.inv_hom_id_assoc e _
  letI : IsIso (pullback.snd p U.ι) := by rw [← he]; infer_instance
  have hT := (isPullback_morphismRestrict p U).flip
  rw [← hT.isoPullback_hom_snd]
  infer_instance

#print axioms actualRestrictionIso_of_covered_principal_squares
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictionIso

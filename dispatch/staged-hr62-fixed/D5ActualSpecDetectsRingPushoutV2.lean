import HROriginalKMSpecHomBySections

/-! Pullback of genuine affine Spec maps detects the actual pushout of
their rings. Both directions use the exact ΓSpecIso already installed;
no unpinned adjunction or choice of different coordinate rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecDetectsPushout
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HROriginalKMSpecHomBySections
universe u
variable {R S A B : CommRingCat.{u}}

def nativeRingMap_of_affineSpecMap (h : Spec S ⟶ Spec R) : R ⟶ S :=
  (Scheme.ΓSpecIso R).inv ≫ h.appTop ≫ (Scheme.ΓSpecIso S).hom

theorem nativeRingMap_of_affineSpecMap_read (f : R ⟶ S) :
    nativeRingMap_of_affineSpecMap (Spec.map f) = f := by
  rw [nativeRingMap_of_affineSpecMap, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem nativeAffineSpecMap_of_ringRead (h : Spec S ⟶ Spec R) :
    Spec.map (nativeRingMap_of_affineSpecMap h) = h := by
  apply affineTarget_coordinate_ext
  rw [← Scheme.ΓSpecIso_inv_naturality]
  simp only [nativeRingMap_of_affineSpecMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem nativeAffineSpecMap_injective {f g : R ⟶ S} (e : Spec.map f = Spec.map g) : f = g :=
  (nativeRingMap_of_affineSpecMap_read f).symm.trans
    ((congrArg nativeRingMap_of_affineSpecMap e).trans (nativeRingMap_of_affineSpecMap_read g))

variable {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ S} {b : B ⟶ S}
variable (P : IsPullback (Spec.map b) (Spec.map a) (Spec.map g) (Spec.map f))

private theorem nativeSpecTest_square (c : PushoutCocone f g) :
    Spec.map c.inr ≫ Spec.map g = Spec.map c.inl ≫ Spec.map f := by
  simpa only [Spec.map_comp] using congrArg (fun z : R ⟶ c.pt => Spec.map z) c.condition.symm

private def nativeSpecTest_lift (c : PushoutCocone f g) : Spec c.pt ⟶ Spec S :=
  P.lift (Spec.map c.inr) (Spec.map c.inl) (nativeSpecTest_square c)

include P in
theorem nativeRingPushout_of_affineSpecPullback : IsPushout f g a b := by
  have w : f ≫ a = g ≫ b := by
    apply nativeAffineSpecMap_injective
    simpa only [Spec.map_comp] using P.w.symm
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun c => nativeRingMap_of_affineSpecMap (nativeSpecTest_lift P c)) ?_ ?_ ?_⟩⟩
  · intro c
    apply nativeAffineSpecMap_injective
    rw [Spec.map_comp, nativeAffineSpecMap_of_ringRead]
    exact P.lift_snd _ _ _
  · intro c
    apply nativeAffineSpecMap_injective
    rw [Spec.map_comp, nativeAffineSpecMap_of_ringRead]
    exact P.lift_fst _ _ _
  · intro c m hleft hright
    apply nativeAffineSpecMap_injective
    rw [nativeAffineSpecMap_of_ringRead]
    apply P.hom_ext
    · rw [← Spec.map_comp, hright]
      exact (P.lift_fst _ _ _).symm
    · rw [← Spec.map_comp, hleft]
      exact (P.lift_snd _ _ _).symm

#print axioms nativeRingMap_of_affineSpecMap_read
#print axioms nativeAffineSpecMap_of_ringRead
#print axioms nativeRingPushout_of_affineSpecPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecDetectsPushout
end

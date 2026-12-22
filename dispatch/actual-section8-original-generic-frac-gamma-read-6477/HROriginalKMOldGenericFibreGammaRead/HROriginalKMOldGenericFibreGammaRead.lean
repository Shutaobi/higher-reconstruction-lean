import HROriginalKMOldGenericFaithfulFieldPullback
import D5ActualContractionGammaHomNaturality

/-! The faithful old generic fibre reads the actual contraction
Γ(O) arrow along the supplied Wire scalar. In particular, the
old Wire injects into the old global structure sections. Neither
surjectivity of Γ nor a Stein factorization is asserted. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HigherReconstruction.D5ActualAffine
open HROriginalKMIndependentOldRawAtlas HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem originalOldWireGamma_faithful_read (a : HROriginalWireBase.Surface K) :
    (originalOldWireFaithfulFieldLift K f hf).appTop.hom
      (nativeActualContractionGammaHom (independentOldRawWireProjection K) a) =
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (f a) := by
  let S := CommRingCat.of F
  let p := originalOldWireFaithfulFieldLift K f hf
  have square : p ≫ independentOldRawWireProjection K = (𝟙 (Spec S)) ≫ Spec.map (CommRingCat.ofHom f) :=
    (originalOldWireFaithfulField_isPullback K f hf).w
  have h := nativeActualContractionGammaHom_natural (independentOldRawWireProjection K)
    (𝟙 (Spec S)) p (CommRingCat.ofHom f) square a
  change p.appTop.hom (nativeActualContractionGammaHom (independentOldRawWireProjection K) a) =
    ((Scheme.ΓSpecIso S).inv ≫ (𝟙 (Spec S)).appTop).hom (f a) at h
  rwa [Scheme.id_appTop, Category.comp_id] at h

theorem originalOldWireGamma_injective_of_faithful :
    Function.Injective (nativeActualContractionGammaHom (independentOldRawWireProjection K)) := by
  intro a b h
  let S := CommRingCat.of F
  let e := Scheme.ΓSpecIso S
  let p := originalOldWireFaithfulFieldLift K f hf
  have h' := congrArg (fun s => p.appTop.hom s) h
  change (originalOldWireFaithfulFieldLift K f hf).appTop.hom
      (nativeActualContractionGammaHom (independentOldRawWireProjection K) a) =
    (originalOldWireFaithfulFieldLift K f hf).appTop.hom
      (nativeActualContractionGammaHom (independentOldRawWireProjection K) b) at h'
  rw [originalOldWireGamma_faithful_read, originalOldWireGamma_faithful_read] at h'
  have comp := congrArg (fun g : S ⟶ S => g.hom) e.inv_hom_id
  apply hf
  calc
    f a = e.hom.hom (e.inv.hom (f a)) := (DFunLike.congr_fun comp (f a)).symm
    _ = e.hom.hom (e.inv.hom (f b)) := congrArg (fun s => e.hom.hom s) h'
    _ = f b := DFunLike.congr_fun comp (f b)

#print axioms originalOldWireGamma_faithful_read
#print axioms originalOldWireGamma_injective_of_faithful
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end

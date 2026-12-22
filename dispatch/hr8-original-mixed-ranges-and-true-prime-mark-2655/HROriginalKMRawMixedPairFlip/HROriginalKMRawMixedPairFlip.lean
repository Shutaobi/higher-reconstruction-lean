import HROriginalKMRawNativeMixedPair

/-! Reversing the two actual raw first sides interchanges the
literal mixed overlap projections. This uses the actual quotient
cocycle, not an arbitrary isomorphism of overlap rings. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawMixedPairFlip

open RawProjectiveMixedSwitch UniversalResidual HROriginalKMRawNativeMixedPair HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem rawMixedPairFlipHom_inverse (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) (hgf : originalVFrameDiff g f ⊆ J) :
    (rawMixedPairChange K s t f g J hgf).hom ≫ (rawMixedPairChange K t s g f J hfg).hom = 𝟙 _ := by
  let a : RawOriginalProjectiveFrame := ⟨s, f⟩
  let b : RawOriginalProjectiveFrame := ⟨t, g⟩
  have haa : originalVFrameDiff a.residual a.residual ⊆ J :=
    rawProjectiveVReference_diff_subset a J
  change exactSpecMap (actualRawProjectiveFrameCutEquiv K b a J hgf).toRingHom ≫
      exactSpecMap (actualRawProjectiveFrameCutEquiv K a b J hfg).toRingHom = 𝟙 _
  have h : (actualRawProjectiveFrameCutTransition K b a J hgf).comp
      (actualRawProjectiveFrameCutTransition K a b J hfg) = RingHom.id (ActualRawProjectiveFrameCut K a J) :=
    (actualRawProjectiveFrameCut_cocycle K a b a J hfg hgf haa).trans
      (actualRawProjectiveFrameCutTransition_refl K a J haa)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, actualRawProjectiveFrameCutEquiv_toRingHom,
    h, CommRingCat.ofHom_id, Spec.map_id]

theorem rawMixedPairFlipHom_fst (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) (hgf : originalVFrameDiff g f ⊆ J) :
    (rawMixedPairChange K s t f g J hgf).hom ≫ rawMixedPairRight K t s g f J hfg =
      rawMixedPairLeft K s f J := by
  rw [rawMixedPairRight, ← Category.assoc, rawMixedPairFlipHom_inverse K s t f g J hfg hgf, Category.id_comp]

#print axioms rawMixedPairFlipHom_inverse
#print axioms rawMixedPairFlipHom_fst
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawMixedPairFlip

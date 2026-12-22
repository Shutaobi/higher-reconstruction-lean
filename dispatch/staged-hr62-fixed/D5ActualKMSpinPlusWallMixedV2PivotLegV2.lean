import D5ActualKMSpinPlusWallMixedV2PivotValues
import D5ActualKMSpinPlusWallV2Affine

/-! All original V₂ pivot-ring elements have the genuine
spin-plus reciprocal read, by extensionality before its
monic pivot quotient. This is the matching leg into the true
original native same-six-chart pair. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalSecondPivotCommon
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallMixedV2PivotRead_eq :
    actualKMSpinPlusWallMixedV2PivotRead K =
      (actualKMSpinPlusWallVLineToMixed K).comp (actualKMSpinPlusWallPivotRead K) := by
  let F := actualKMSpinPlusWallMixedV2PivotRead K
  let W := actualKMSpinPlusWallPivotRead K
  let g := actualKMSpinPlusWallVLineToMixed K
  have h : F.comp (eAtMk K 2) = (g.comp W).comp (eAtMk K 2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change F (eAtCoeff K 2 a) = g (W (eAtCoeff K 2 a))
      exact (actualKMSpinPlusWallMixedV2PivotRead_coeff K a).trans
        (congrArg (fun z => g z) (actualKMSpinPlusWallPivotRead_coeff K a).symm)
    · intro b
      cases b
      · change F (pAt K 2) = g (W (pAt K 2))
        exact (actualKMSpinPlusWallMixedV2PivotRead_p K).trans
          (congrArg (fun z => g z) (actualKMSpinPlusWallPivotRead_p K).symm)
      · change F (qAt K 2) = g (W (qAt K 2))
        exact (actualKMSpinPlusWallMixedV2PivotRead_q K).trans
          ((map_one g).symm.trans (congrArg (fun z => g z) (actualKMSpinPlusWallPivotRead_q K).symm))
  have hq : Function.Surjective (eAtMk K 2) := Ideal.Quotient.mk_surjective
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := hq a
  exact DFunLike.congr_fun h z

theorem actualKMSpinPlusWallMixedOldVRead_V2_arrow :
    Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallMixedOldVRead K)) ≫ commonToPivot K 2 =
      Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallVLineToMixed K)) ≫
        Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallPivotRead K)) := by
  change Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallMixedOldVRead K)) ≫
    Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallMixedV2OriginalRing K)) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : EAt K 2 →+* ActualKMSpinPlusWallUMixed K => Spec.map (CommRingCat.ofHom f))
    (actualKMSpinPlusWallMixedV2PivotRead_eq K)

#print axioms actualKMSpinPlusWallMixedV2PivotRead_eq
#print axioms actualKMSpinPlusWallMixedOldVRead_V2_arrow
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

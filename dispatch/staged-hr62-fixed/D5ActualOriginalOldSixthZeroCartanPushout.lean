import D5ActualOriginalOldSixthZeroCartanPolynomialOpen

/-! Transport the Cartan-origin pushout at the literal Pu*H denominator
back to the original old sixth chart. The old Wire-Cartan algebra map is
the exact composite used by the checked polynomial elimination. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMSixthPuHPolynomial HROriginalKMOriginalCartanBase
open HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalOldSixthZeroCartanRead :
    OldUPrincipal K →+* OriginalOldSixthZeroCartanPolynomialOpen K :=
  (originalOldSixthZeroCartanPolynomialRead K).comp (oldSixthPuHPolynomialEquiv K).toRingHom

theorem originalOldSixthZeroCartan_isPushout :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (oldUPuBScalar K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanPolynomialScalar K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanRead K)) := by
  let e := oldSixthPuHPolynomialEquiv K
  have he : e.toRingHom.comp (oldUPuBScalar K) = oldSixthPuHBaseScalar K := by
    rw [← originalSixthSurfaceScalar_Cartan]
    exact oldSixthPuHPolynomialEquiv_exact_Cartan K
  refine (originalOldSixthZeroCartanPolynomialOpen_isPushout K).of_iso
    (Iso.refl _) (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change e.symm (oldSixthPuHBaseScalar K b) = oldUPuBScalar K b
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (congrArg (fun f : OriginalParameters K →+* OldSixthPuHPolynomialRing K => f b) he).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change originalOldSixthZeroCartanPolynomialRead K a =
      originalOldSixthZeroCartanPolynomialRead K (e (e.symm a))
    rw [RingEquiv.apply_symm_apply]

#print axioms originalOldSixthZeroCartanRead
#print axioms originalOldSixthZeroCartan_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

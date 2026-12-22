import D5GeoKMUniversalFirstFullWireOverlapMaps
import D5GeoKMUniversalFirstActualUCutEquiv

/-! The full first u-wire reciprocal localization is the localization
of the actual original C_u at V. This pins the literal original A
generator, not just the abstract ring isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev FullFirstOldUReciprocal := Localization.Away (oldUCoeff K (oldUV K))

private theorem fullFirstUCut_ratio_map :
    actualFirstUCutEquiv K (fullFirstURatio K) = oldUCoeff K (oldUV K) := by
  change firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C (oldUV K))) = _
  rw [firstUProductCutToChart_read, firstURawToChart_C]

private theorem fullFirstUCut_localizer_transport :
    (Submonoid.powers (fullFirstURatio K)).map (actualFirstUCutEquiv K).toMonoidHom =
      Submonoid.powers (oldUCoeff K (oldUV K)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (fullFirstUCut_ratio_map K)

def fullFirstUCutLocalizedEquiv : FullFirstUReciprocal K ≃+* FullFirstOldUReciprocal K :=
  IsLocalization.ringEquivOfRingEquiv (FullFirstUReciprocal K) (FullFirstOldUReciprocal K)
    (actualFirstUCutEquiv K) (fullFirstUCut_localizer_transport K)

theorem fullFirstUCutLocalizedEquiv_A :
    fullFirstUCutLocalizedEquiv K (fullFirstURawRead K (firstUProdA K)) =
      algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K) := by
  have ha : actualFirstUCutEquiv K (firstUProductCutRead K (firstUProdA K)) = oldUA K := by
    change firstUProductCutToChart K (firstUProductCutRead K (firstUProdA K)) = oldUA K
    rw [firstUProductCutToChart_read, firstURawToChart_A]
  exact (IsLocalization.ringEquivOfRingEquiv_eq (S := FullFirstUReciprocal K)
    (Q := FullFirstOldUReciprocal K) (fullFirstUCut_localizer_transport K)
    (firstUProductCutRead K (firstUProdA K))).trans
      (congrArg (algebraMap (OldUChart K) (FullFirstOldUReciprocal K)) ha)

#print axioms fullFirstUCutLocalizedEquiv
#print axioms fullFirstUCutLocalizedEquiv_A

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

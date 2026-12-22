import HROriginalKMSecondPivotSpec
import D5GeoKMUniversalSixthActualOldVDoubleOverlapBase
import D5GeoKMUniversalFirstActualOldBNonzero

/-! The exact old-v common open denominator D(P_v U), before any named chart is pulled back. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open W4Universal UniversalResidual HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K]

def denomInOldV : OldVChart K := oldVProduct K * originalOldVU K

theorem oldCommon_isLocalization : IsLocalization.Away (denomInOldV K) (OldVDenseU K) :=
  IsLocalization.Away.mul' (OldVDense K) (OldVDenseU K) (oldVProduct K) (originalOldVU K)

def commonToOldV : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom ((exactOldVDenseURead K).comp (oldVOpen K)))

theorem commonToOldV_open : IsOpenImmersion (commonToOldV K) := by
  letI := oldCommon_isLocalization K
  exact IsOpenImmersion.of_isLocalization (S := OldVDenseU K) (denomInOldV K)


theorem oldCommon_range :
    Set.range (commonToOldV K).base =
      (↑(PrimeSpectrum.basicOpen (denomInOldV K)) : Set (PrimeSpectrum (OldVChart K))) := by
  letI := oldCommon_isLocalization K
  exact PrimeSpectrum.localization_away_comap_range (OldVDenseU K) (denomInOldV K)

#print axioms oldCommon_isLocalization
#print axioms commonToOldV_open
#print axioms oldCommon_range

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

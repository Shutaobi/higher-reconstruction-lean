import D5GeoKMOriginalNativeVVSwap
import D5GeoKMOriginalNativeVVSecondLeg

/-! Both projections commute with the actual native reversal.
In particular the second leg is the other genuine native principal
open followed by the original reversal, not a scalar-only map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

open W4Universal UniversalResidual W4NativeSpecialization HROriginalSecondChartOriginalSurface

theorem originalNativeVVFirst_old_cat :
    CommRingCat.ofHom (residualNative c i r) ≫ CommRingCat.ofHom (originalNativeVVFirst c i r s) =
      originalSixPairFstRing K (some r) (some s) ≫ CommRingCat.ofHom (originalNativeVVOld c i r s) :=
  CommRingCat.hom_ext (RingHom.ext (originalNativeVVFirst_old c i r s))

theorem originalNativeVVSecond_old_cat :
    CommRingCat.ofHom (residualNative c i s) ≫ CommRingCat.ofHom (originalNativeVVSecond c i r s) =
      originalSixPairSndRing K (some r) (some s) ≫ CommRingCat.ofHom (originalNativeVVOld c i r s) :=
  CommRingCat.hom_ext (RingHom.ext (originalNativeVVSecond_old c i r s))

theorem originalNativeVVSwap_reads_second :
    CommRingCat.ofHom (originalNativeVVFirst c i s r) ≫ originalNativeVVSwap c i r s =
      CommRingCat.ofHom (originalNativeVVSecond c i r s) := by
  apply (originalFiveCompleted_isPushout_overWire c i s).hom_ext
  · rw [← Category.assoc, originalNativeVVFirst_old_cat, Category.assoc,
      originalNativeVVSwap_old, ← Category.assoc, originalSixPairSwapRing_reads_snd, originalNativeVVSecond_old_cat]
  · change CommRingCat.ofHom (originalFiveCompletedBase c i s) ≫
          (CommRingCat.ofHom (originalNativeVVFirst c i s r) ≫ originalNativeVVSwap c i r s) =
        CommRingCat.ofHom ((originalNativeVVSecond c i r s).comp (originalFiveCompletedBase c i s))
    rw [← Category.assoc]
    change CommRingCat.ofHom (originalNativeVVBase c i s r) ≫ originalNativeVVSwap c i r s = _
    rw [originalNativeVVSwap_completed, originalNativeVVSecond_completed]

theorem originalNativeVVSwap_reads_first :
    CommRingCat.ofHom (originalNativeVVSecond c i s r) ≫ originalNativeVVSwap c i r s =
      CommRingCat.ofHom (originalNativeVVFirst c i r s) := by
  rw [← originalNativeVVSwap_reads_second c i s r, Category.assoc,
    originalNativeVVSwap_involution, Category.comp_id]

#print axioms originalNativeVVSwap_reads_second
#print axioms originalNativeVVSwap_reads_first
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide

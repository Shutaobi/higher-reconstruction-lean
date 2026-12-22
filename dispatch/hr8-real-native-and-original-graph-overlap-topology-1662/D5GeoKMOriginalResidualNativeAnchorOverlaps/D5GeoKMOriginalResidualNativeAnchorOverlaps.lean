import D5GeoKMOriginalResidualGraphOpenScheme
import D5GeoKMOriginalResidualNativeOverlapTensorMaps

/-! On the same marked native pivot, the original product-overlap
denominator may be replaced by its actual extreme ratio. The
equivalences commute with the native chart ring maps; none replaces
the overlap by the smaller D(P_v) open. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open UniversalResidual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private theorem universal_right_anchor (r s : Fin 5) (h : r < s) :
    PrimeSpectrum.basicOpen (pivotSwitchDenominator K r (changingSlots r s)) =
      PrimeSpectrum.basicOpen (projectiveValueAt K r (lastChangedRatio s)) := by
  apply SetLike.coe_injective
  exact (pivotGraphOverlapOpen_range K r (changingSlots r s)).symm.trans
    (original_right_pivot_image K r s h)

private theorem universal_left_anchor (r s : Fin 5) (h : r < s) :
    PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (changingSlots r s)) =
      PrimeSpectrum.basicOpen (projectiveValueAt K s (firstChangedRatio r s h)) := by
  apply SetLike.coe_injective
  exact (pivotGraphOverlapOpen_range K s (changingSlots r s)).symm.trans
    (original_left_pivot_image K r s h)

theorem original_native_right_anchor (r s : Fin 5) (h : r < s) :
    PrimeSpectrum.basicOpen (nativeSwitchDen c i r (changingSlots r s)) =
      PrimeSpectrum.basicOpen (residualNative c i r (projectiveValueAt K r (lastChangedRatio s))) := by
  have e := congrArg (TopologicalSpace.Opens.comap (PrimeSpectrum.comap (residualNative c i r)))
    (universal_right_anchor (K := K) r s h)
  simpa only [PrimeSpectrum.comap_basicOpen] using e

theorem original_native_left_anchor (r s : Fin 5) (h : r < s) :
    PrimeSpectrum.basicOpen (nativeSwitchDen c i s (changingSlots r s)) =
      PrimeSpectrum.basicOpen (residualNative c i s (projectiveValueAt K s (firstChangedRatio r s h))) := by
  have e := congrArg (TopologicalSpace.Opens.comap (PrimeSpectrum.comap (residualNative c i s)))
    (universal_left_anchor (K := K) r s h)
  simpa only [PrimeSpectrum.comap_basicOpen] using e

section CanonicalComparison
variable {R : Type u} [CommRing R]

private def comparePrincipal (a b : R) (h : PrimeSpectrum.basicOpen b ≤ PrimeSpectrum.basicOpen a) :
    Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift (S := Localization.Away a) (g := algebraMap R (Localization.Away b)) a
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Localization.Away b)).mp h)

private theorem comparePrincipal_read (a b : R) (h : PrimeSpectrum.basicOpen b ≤ PrimeSpectrum.basicOpen a)
    (x : R) :
    comparePrincipal a b h (algebraMap R (Localization.Away a) x) =
      algebraMap R (Localization.Away b) x :=
  IsLocalization.Away.lift_eq (S := Localization.Away a) (g := algebraMap R (Localization.Away b)) a
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Localization.Away b)).mp h) x

private theorem comparePrincipal_roundtrip (a b : R)
    (ha : PrimeSpectrum.basicOpen b ≤ PrimeSpectrum.basicOpen a)
    (hb : PrimeSpectrum.basicOpen a ≤ PrimeSpectrum.basicOpen b) :
    (comparePrincipal b a hb).comp (comparePrincipal a b ha) = RingHom.id (Localization.Away a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro x
  change comparePrincipal b a hb (comparePrincipal a b ha (algebraMap R (Localization.Away a) x)) =
    algebraMap R (Localization.Away a) x
  rw [comparePrincipal_read, comparePrincipal_read]

private def compareEqualPrincipal (a b : R) (h : PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen b) :
    Localization.Away a ≃+* Localization.Away b :=
  RingEquiv.ofRingHom (comparePrincipal a b h.symm.le) (comparePrincipal b a h.le)
    (comparePrincipal_roundtrip b a h.le h.symm.le)
    (comparePrincipal_roundtrip a b h.symm.le h.le)

private theorem compareEqualPrincipal_read (a b : R)
    (h : PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen b) (x : R) :
    compareEqualPrincipal a b h (algebraMap R (Localization.Away a) x) =
      algebraMap R (Localization.Away b) x :=
  comparePrincipal_read a b h.symm.le x

end CanonicalComparison

def nativeRightAnchorEquiv (r s : Fin 5) (h : r < s) :
    NativeSwitchedPivot c i r (changingSlots r s) ≃+*
      Localization.Away (residualNative c i r (projectiveValueAt K r (lastChangedRatio s))) :=
  compareEqualPrincipal _ _ (original_native_right_anchor c i r s h)

def nativeLeftAnchorEquiv (r s : Fin 5) (h : r < s) :
    NativeSwitchedPivot c i s (changingSlots r s) ≃+*
      Localization.Away (residualNative c i s (projectiveValueAt K s (firstChangedRatio r s h))) :=
  compareEqualPrincipal _ _ (original_native_left_anchor c i r s h)

theorem nativeRightAnchorEquiv_on_chart (r s : Fin 5) (h : r < s) (a : NativePivotAt c i r) :
    nativeRightAnchorEquiv c i r s h
      (openNativeSwitchedPivot c i r (changingSlots r s) a) =
        algebraMap (NativePivotAt c i r)
          (Localization.Away (residualNative c i r (projectiveValueAt K r (lastChangedRatio s)))) a :=
  compareEqualPrincipal_read _ _ (original_native_right_anchor c i r s h) a

theorem nativeLeftAnchorEquiv_on_chart (r s : Fin 5) (h : r < s) (a : NativePivotAt c i s) :
    nativeLeftAnchorEquiv c i r s h
      (openNativeSwitchedPivot c i s (changingSlots r s) a) =
        algebraMap (NativePivotAt c i s)
          (Localization.Away (residualNative c i s (projectiveValueAt K s (firstChangedRatio r s h)))) a :=
  compareEqualPrincipal_read _ _ (original_native_left_anchor c i r s h) a

#print axioms original_native_right_anchor
#print axioms original_native_left_anchor
#print axioms nativeRightAnchorEquiv
#print axioms nativeLeftAnchorEquiv
#print axioms nativeRightAnchorEquiv_on_chart
#print axioms nativeLeftAnchorEquiv_on_chart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

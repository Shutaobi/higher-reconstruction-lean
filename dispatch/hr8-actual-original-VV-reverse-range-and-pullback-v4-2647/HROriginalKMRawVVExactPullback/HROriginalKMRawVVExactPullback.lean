import HROriginalKMRawVVReverseRange
import HROriginalKMRawVVNativeGlue
import HROriginalKMNativePullbackRange

/-! Exact raw V/V overlap on the literal minimal product of changed
coordinates. This is both a range equality and a genuine Scheme
pullback, not just containment in the intrinsic target overlap. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVExactPullback

open UniversalResidual HROriginalKMRawGraphPrincipalOpens HROriginalKMRawVNativeLanding
open HROriginalKMRawVVReverseRange HROriginalKMRawVVNativeGlue HROriginalKMRawNativeSamePair
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalFrameDiff_reverse_subset (f g : Fin 4 → Bool) :
    originalVFrameDiff g f ⊆ originalVFrameDiff f g := by
  intro j hj
  exact (originalVFrameDiff_mem f g j).mpr (Ne.symm ((originalVFrameDiff_mem g f j).mp hj))

theorem rawVV_exact_range (f g : Fin 4 → Bool) :
    Set.range (rawSamePairLeft K true f (originalVFrameDiff f g)).base =
      (originalRawVIntoSix K f).base ⁻¹' Set.range (originalRawVIntoSix K g).base := by
  let J := originalVFrameDiff f g
  let hj := originalFrameDiff_reverse_subset f g
  have hw := rawVVNativeGlue_agrees K f g J hj
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    use (rawSamePairRight K true f g J hj).base y
    simpa only [Scheme.comp_base_apply] using
      congrArg (fun a => a.base y) hw.symm
  · rintro ⟨y, hy⟩
    change x ∈ Set.range (rawSamePairLeft K true f J).base
    change x ∈ Set.range (HROriginalKMPrincipalRingScheme.exactSpecMap (rawSameSideFstRing K true f J)).base
    rw [rawSameSideFstRange]
    exact rawVV_exact_reverse K f g x y hy.symm

theorem rawVV_exact_pullback (f g : Fin 4 → Bool) :
    IsPullback (rawSamePairLeft K true f (originalVFrameDiff f g))
      (rawSamePairRight K true f g (originalVFrameDiff f g) (originalFrameDiff_reverse_subset f g))
      (originalRawVIntoSix K f) (originalRawVIntoSix K g) := by
  letI := originalRawVIntoSix_open K g
  letI := rawSamePairLeft_open K true f (originalVFrameDiff f g)
  exact nativePullback_from_preimage
    (rawVVNativeGlue_agrees K f g (originalVFrameDiff f g) (originalFrameDiff_reverse_subset f g))
    (rawVV_exact_range K f g)

#print axioms rawVV_exact_range
#print axioms rawVV_exact_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVVExactPullback

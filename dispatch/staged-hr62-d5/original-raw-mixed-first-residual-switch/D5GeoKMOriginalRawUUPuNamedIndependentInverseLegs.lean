import D5GeoKMOriginalRawUUPuNamedPairRing
import D5GeoKMOriginalRawUUPuSharedRightProjection

/-! The reciprocal swap and the two named overlap identifications
cohere on their one original base ring. The inverse comparison
reads BOTH independently built original raw-cut legs. This supplies
a ring input to the outer atlas, not a Scheme gluing theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual HROriginalKMRawGraphPrincipalOpens HROriginalKMSixChartSurfaceRingDiagram
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance namedIndependentOriginalAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance namedIndependentOriginalRawRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

private theorem originalRawUUPuPair_base_ringHom_ext (f g : Fin 4 → Bool) {T : Type v} [CommRing T]
    {a b : OriginalRawUUPuPairRing K f g →+* T}
    (h : a.comp (originalRawUUPuPairBase K f g) = b.comp (originalRawUUPuPairBase K f g)) : a = b := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (originalRawUUPuPairMark K f g))
  let d := sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip f)
  letI : IsLocalization.Away d (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) :=
    inferInstanceAs (IsLocalization.Away d (Localization.Away d))
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro z
  exact DFunLike.congr_fun h z

theorem originalRawUUPuPairComparison_coheres (f g : Fin 4 → Bool) {T : Type v} [CommRing T]
    (a : OriginalRawUUPuPairRing K f g →+* T) (b : OriginalRawUUPuPairRing K g f →+* T)
    (h : a.comp (originalRawUUPuPairBase K f g) = b.comp (originalRawUUPuPairBase K g f)) :
    b.comp (originalRawUUPuPairEquiv K f g).toRingHom = a := by
  apply originalRawUUPuPair_base_ringHom_ext K f g
  apply RingHom.ext
  intro z
  change b (originalRawUUPuPairEquiv K f g (originalRawUUPuPairBase K f g z)) =
    a (originalRawUUPuPairBase K f g z)
  rw [originalRawUUPuPairEquiv_base]
  exact (DFunLike.congr_fun h z).symm

theorem originalRawUUSharedPuNamedInverse_reads (f g : Fin 4 → Bool) {T : Type v} [CommRing T]
    (a : OriginalRawUUPuPairRing K f g ≃+* T) (b : OriginalRawUUPuPairRing K g f ≃+* T)
    (h : a.toRingHom.comp (originalRawUUPuPairBase K f g) = b.toRingHom.comp (originalRawUUPuPairBase K g f)) :
    (∀ x : OriginalRawFrameClosureRing K false f,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (a (originalRawUUPuAlternatePairRead K f g x)) =
        originalRawUUSharedPuRead K f g (rawSameSideFstRing K false f (originalVFrameDiff f g) x)) ∧
    (∀ y : OriginalRawFrameClosureRing K false g,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (b (originalRawUUPuAlternatePairRead K g f y)) =
        originalRawUUSharedPuRead K f g
          (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx) y)) := by
  let e := (originalRawUUSharedPuEquiv K f g).trans a
  constructor
  · intro x
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    change a (originalRawUUPuAlternatePairRead K f g x) = a
      (originalRawUUSharedPuEquiv K f g (originalRawUUSharedPuRead K f g
        (rawSameSideFstRing K false f (originalVFrameDiff f g) x)))
    rw [originalRawUUSharedPuEquiv_left_reads]
  · intro y
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    change b (originalRawUUPuAlternatePairRead K g f y) = a (originalRawUUSharedPuRightImage K f g y)
    have hr := DFunLike.congr_fun (originalRawUUSharedPuEquiv_right_reads K f g) y
    have hn := DFunLike.congr_fun (originalRawUUPuPairComparison_coheres K f g a.toRingHom b.toRingHom h)
      (originalRawUUSharedPuRightImage K f g y)
    exact (congrArg b hr).symm.trans hn

theorem originalRawUUSharedPuNamedSelfInverse_actual (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) :
    let a := originalRawUUPuToNamedSixSelfEquiv K f g h
    let b := originalRawUUPuToNamedSixSelfEquiv K g f ⟨h.2, h.1⟩
    (∀ x : OriginalRawFrameClosureRing K false f,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (a (originalRawUUPuAlternatePairRead K f g x)) =
        originalRawUUSharedPuRead K f g (rawSameSideFstRing K false f (originalVFrameDiff f g) x)) ∧
    (∀ y : OriginalRawFrameClosureRing K false g,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (b (originalRawUUPuAlternatePairRead K g f y)) =
        originalRawUUSharedPuRead K f g
          (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx) y)) := by
  apply originalRawUUSharedPuNamedInverse_reads K f g
  apply RingHom.ext
  intro z
  exact (originalRawUUPuToNamedSixSelf_reads K f g h z).trans (originalRawUUPuToNamedSixSelf_reads K g f ⟨h.2, h.1⟩ z).symm

theorem originalRawUUSharedPuNamedMixedInverse_actual (f g : Fin 4 → Bool) (i : Fin 5)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    let h' : ¬ (originalRawSixthBoundaryFrame g ∧ originalRawSixthBoundaryFrame f) := fun hp => h ⟨hp.2, hp.1⟩
    let a := originalRawUUPuToNamedSixMixedEquiv K f g i h
    let b := originalRawUUPuToNamedSixMixedEquiv K g f i h'
    (∀ x : OriginalRawFrameClosureRing K false f,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (a (originalRawUUPuAlternatePairRead K f g x)) =
        originalRawUUSharedPuRead K f g (rawSameSideFstRing K false f (originalVFrameDiff f g) x)) ∧
    (∀ y : OriginalRawFrameClosureRing K false g,
      ((originalRawUUSharedPuEquiv K f g).trans a).symm (b (originalRawUUPuAlternatePairRead K g f y)) =
        originalRawUUSharedPuRead K f g
          (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx) y)) := by
  let h' : ¬ (originalRawSixthBoundaryFrame g ∧ originalRawSixthBoundaryFrame f) := fun hp => h ⟨hp.2, hp.1⟩
  apply originalRawUUSharedPuNamedInverse_reads K f g
  apply RingHom.ext
  intro z
  exact (originalRawUUPuToNamedSixMixed_reads K f g i h z).trans
    (originalRawUUPuToNamedSixMixed_reads K g f i h' z).symm

#print axioms originalRawUUPuPairComparison_coheres
#print axioms originalRawUUSharedPuNamedInverse_reads
#print axioms originalRawUUSharedPuNamedSelfInverse_actual
#print axioms originalRawUUSharedPuNamedMixedInverse_actual

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

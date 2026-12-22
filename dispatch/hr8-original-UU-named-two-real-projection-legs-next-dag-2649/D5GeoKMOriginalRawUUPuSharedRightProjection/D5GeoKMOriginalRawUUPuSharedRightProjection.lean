import D5GeoKMOriginalRawUUPuSharedLocalization
import D5GeoKMOriginalRawUUIndependentProjectionGenerators
import D5GeoKMOriginalRawUUPuPairCoordinates

/-! The second projection is the *original* right raw cut projection,
not one defined by the new comparison. Compare its literal C and X
generators with the opposite alternate localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalUUSharedRightAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUUSharedRightRawRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))
local instance originalUUSharedRightPairRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K false f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K false f J))

def originalRawUUSharedPuRightImage (f g : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false g →+* OriginalRawUUPuPairRing K f g :=
  (originalRawUUSharedPuEquiv K f g).toRingHom.comp ((originalRawUUSharedPuRead K f g).comp
    (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx)))

private theorem originalRawUUSharedPuRightImage_C (f g : Fin 4 → Bool) (a : FirstUProduct K) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeC K g a)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeC K g a) := by
  change originalRawUUPuPairEquiv K f g (originalRawUUSharedPuEquiv K f g (originalRawUUSharedPuRead K f g
    (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx) (originalRawUUWholeC K g a)))) = _
  rw [originalRawUUIndependentProjection_C K f g (originalVFrameDiff f g) (fun _ hx => hx),
    originalRawUUSharedPuEquiv_left_reads]
  let sf := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)
  let sg := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip g)
  change originalRawUUPuPairEquiv K f g
      (algebraMap sf (OriginalRawUUPuPairRing K f g) (originalWholeRawUSixthPuRead K f
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a)))) =
    algebraMap sg (OriginalRawUUPuPairRing K g f) (originalWholeRawUSixthPuRead K g
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K g) (MvPolynomial.C a)))
  rw [originalWholeRawUSixthPuRead_C K f, originalWholeRawUSixthPuRead_C K g]
  exact originalRawUUPuPairEquiv_base K f g (oldUPrincipalRead K (firstURawToChart K a))

private theorem originalRawUUSharedPuRightImage_X_fixed (f g : Fin 4 → Bool) (j : Fin 4)
    (hj : j ∉ originalVFrameDiff f g) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j) := by
  have he : f j = g j := by
    by_contra h
    exact hj ((originalVFrameDiff_mem f g j).mpr h)
  change originalRawUUPuPairEquiv K f g (originalRawUUSharedPuEquiv K f g (originalRawUUSharedPuRead K f g
    (originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx) (originalRawUUWholeX K g j)))) = _
  rw [originalRawUUIndependentProjection_X_fixed K f g (originalVFrameDiff f g) (fun _ hx => hx) j hj,
    originalRawUUSharedPuEquiv_left_reads]
  exact originalRawUUPuPairEquiv_sameRatio K f g j he

private theorem originalRawUUSharedPuRightImage_X_recip (f g : Fin 4 → Bool) (j : Fin 4)
    (hj : j ∈ originalVFrameDiff f g) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j) := by
  let e := originalRawUUPuPairEquiv K f g
  let F := rawSameSideFstRing K false f (originalVFrameDiff f g)
  let G := originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx)
  let k := (originalRawUUSharedPuEquiv K f g).toRingHom.comp (originalRawUUSharedPuRead K f g)
  let x := originalRawUUPuPairCoord K f g j
  let y := originalRawUUPuPairCoord K g f j
  let a := originalRawUUWholeX K f j
  let b := originalRawUUWholeX K g j
  have hleft : k (F a) = x := originalRawUUSharedPuEquiv_left_reads K f g a
  have hright : k (G b) = originalRawUUSharedPuRightImage K f g b := rfl
  have hr := congrArg k (originalRawUUIndependentProjection_X_recip K f g (originalVFrameDiff f g) (fun _ hx => hx) j hj)
  change k (F a * G b) = k 1 at hr
  rw [map_mul, map_one, hleft, hright] at hr
  have hh := congrArg e hr
  change e (x * originalRawUUSharedPuRightImage K f g b) = e 1 at hh
  rw [map_mul, map_one] at hh
  have hc : e x * y = 1 := originalRawUUPuPairEquiv_changedRatio K f g j ((originalVFrameDiff_mem f g j).mp hj)
  exact (isUnit_of_mul_eq_one _ _ hc).mul_left_cancel (hh.trans hc.symm)

theorem originalRawUUSharedPuEquiv_right_reads (f g : Fin 4 → Bool) :
    (originalRawUUPuPairEquiv K f g).toRingHom.comp (originalRawUUSharedPuRightImage K f g) =
      originalRawUUPuAlternatePairRead K g f := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact originalRawUUSharedPuRightImage_C K f g a
  · intro j
    by_cases h : j ∈ originalVFrameDiff f g
    · exact originalRawUUSharedPuRightImage_X_recip K f g j h
    · exact originalRawUUSharedPuRightImage_X_fixed K f g j h

theorem originalRawUUSharedPuEquiv_right_inverse (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false g) :
    (originalRawUUPuPairEquiv K f g).symm (originalRawUUPuAlternatePairRead K g f a) =
      originalRawUUSharedPuRightImage K f g a := by
  let e := originalRawUUPuPairEquiv K f g
  have h : e (originalRawUUSharedPuRightImage K f g a) = originalRawUUPuAlternatePairRead K g f a :=
    DFunLike.congr_fun (originalRawUUSharedPuEquiv_right_reads K f g) a
  exact (congrArg e.symm h).symm.trans (e.symm_apply_apply (originalRawUUSharedPuRightImage K f g a))

#print axioms originalRawUUSharedPuEquiv_right_reads
#print axioms originalRawUUSharedPuEquiv_right_inverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

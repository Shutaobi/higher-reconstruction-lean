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

local instance originalUUSharedRightAltCommRing (f : Fin 4 → Bool) :
    CommRing (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) :=
  inferInstanceAs (CommRing (Localization.Away (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip f))))
local instance originalUUSharedRightPairLocCommRing (f g : Fin 4 → Bool) :
    CommRing (OriginalRawUUPuPairRing K f g) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawUUPuPairMark K f g)))

private theorem originalUURight_recipient_ext {R P T : Type u} [CommRing R] [CommRing P] [CommRing T]
    (q : MvPolynomial (Fin 4) R →+* P) (hq : Function.Surjective q) (F G : P →+* T)
    (hC : ∀ c : R, F (q (MvPolynomial.C c)) = G (q (MvPolynomial.C c)))
    (hX : ∀ j : Fin 4, F (q (MvPolynomial.X j)) = G (q (MvPolynomial.X j))) : F = G := by
  have hc : F.comp q = G.comp q := by
    apply MvPolynomial.ringHom_ext
    · exact hC
    · exact hX
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := hq a
  exact DFunLike.congr_fun hc x

/-- Prove the final read directly in the exact RingEquiv coercion used by
the application. This avoids a dependent conversion from RingHom.app on
two nested localizations back to the original RingEquiv pointwise head. -/
private theorem originalUURight_reciprocal_read {P Q : Type u} [CommRing P] [CommRing Q]
    (e : P ≃+* Q) (a b : P) (c read : Q)
    (hab : a * b = 1) (hac : e a * c = 1) (hread : read = c) : e b = read := by
  have h : e a * e b = 1 := by rw [← map_mul, hab, map_one]
  exact ((isUnit_of_mul_eq_one _ _ hac).mul_left_cancel (h.trans hac.symm)).trans hread.symm

private def originalUUSharedToAlt (f g : Fin 4 → Bool) :
    OriginalRawUUSharedRing K f g →+* OriginalRawUUPuPairRing K f g :=
  (originalRawUUSharedPuEquiv K f g).toRingHom.comp (originalRawUUSharedPuRead K f g)

private def originalUUSharedRightLeg (f g : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false g →+* OriginalRawUUSharedRing K f g :=
  originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ hx => hx)

def originalRawUUSharedPuRightImage (f g : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false g →+* OriginalRawUUPuPairRing K f g :=
  (originalUUSharedToAlt K f g).comp (originalUUSharedRightLeg K f g)

private theorem originalUUSharedToAlt_left (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false f) :
    originalUUSharedToAlt K f g (rawSameSideFstRing K false f (originalVFrameDiff f g) a) =
      originalRawUUPuAlternatePairRead K f g a :=
  originalRawUUSharedPuEquiv_left_reads K f g a

private theorem originalUUSharedAltRead_C (f g : Fin 4 → Bool) (a : FirstUProduct K) :
    originalRawUUPuAlternatePairRead K f g (originalRawUUWholeC K f a) =
      originalRawUUPuPairBase K f g (oldUPrincipalRead K (firstURawToChart K a)) :=
  congrArg (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
    (OriginalRawUUPuPairRing K f g)) (originalWholeRawUSixthPuRead_C K f a)

private theorem originalUUSharedAltRead_X (f g : Fin 4 → Bool) (j : Fin 4) :
    originalRawUUPuAlternatePairRead K f g (originalRawUUWholeX K f j) = originalRawUUPuPairCoord K f g j := rfl

private theorem originalRawUUSharedPuRightImage_C (f g : Fin 4 → Bool) (a : FirstUProduct K) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeC K g a)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeC K g a) := by
  let E : OriginalRawUUPuPairRing K f g →+* OriginalRawUUPuPairRing K g f := (originalRawUUPuPairEquiv K f g).toRingHom
  let b := oldUPrincipalRead K (firstURawToChart K a)
  have hC : originalUUSharedRightLeg K f g (originalRawUUWholeC K g a) =
      rawSameSideFstRing K false f (originalVFrameDiff f g) (originalRawUUWholeC K f a) :=
    originalRawUUIndependentProjection_C K f g (originalVFrameDiff f g) (fun _ hx => hx) a
  have hread : originalRawUUSharedPuRightImage K f g (originalRawUUWholeC K g a) =
      originalRawUUPuAlternatePairRead K f g (originalRawUUWholeC K f a) :=
    (congrArg (originalUUSharedToAlt K f g) hC).trans (originalUUSharedToAlt_left K f g (originalRawUUWholeC K f a))
  calc
    _ = E (originalRawUUPuAlternatePairRead K f g (originalRawUUWholeC K f a)) := congrArg E hread
    _ = E (originalRawUUPuPairBase K f g b) := congrArg E (originalUUSharedAltRead_C K f g a)
    _ = originalRawUUPuPairBase K g f b := originalRawUUPuPairEquiv_base K f g b
    _ = _ := (originalUUSharedAltRead_C K g f a).symm

private theorem originalRawUUSharedPuRightImage_X_fixed (f g : Fin 4 → Bool) (j : Fin 4)
    (hj : j ∉ originalVFrameDiff f g) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j) := by
  let E : OriginalRawUUPuPairRing K f g →+* OriginalRawUUPuPairRing K g f := (originalRawUUPuPairEquiv K f g).toRingHom
  have he : f j = g j := by
    by_contra h
    exact hj ((originalVFrameDiff_mem f g j).mpr h)
  have hX : originalUUSharedRightLeg K f g (originalRawUUWholeX K g j) =
      rawSameSideFstRing K false f (originalVFrameDiff f g) (originalRawUUWholeX K f j) :=
    originalRawUUIndependentProjection_X_fixed K f g (originalVFrameDiff f g) (fun _ hx => hx) j hj
  have hread : originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j) =
      originalRawUUPuAlternatePairRead K f g (originalRawUUWholeX K f j) :=
    (congrArg (originalUUSharedToAlt K f g) hX).trans (originalUUSharedToAlt_left K f g (originalRawUUWholeX K f j))
  calc
    _ = E (originalRawUUPuAlternatePairRead K f g (originalRawUUWholeX K f j)) := congrArg E hread
    _ = E (originalRawUUPuPairCoord K f g j) := congrArg E (originalUUSharedAltRead_X K f g j)
    _ = originalRawUUPuPairCoord K g f j := originalRawUUPuPairEquiv_sameRatio K f g j he
    _ = _ := (originalUUSharedAltRead_X K g f j).symm

private theorem originalRawUUSharedPuRightImage_X_recip (f g : Fin 4 → Bool) (j : Fin 4)
    (hj : j ∈ originalVFrameDiff f g) :
    originalRawUUPuPairEquiv K f g (originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j)) =
      originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j) := by
  let k := originalUUSharedToAlt K f g
  let a := originalRawUUWholeX K f j
  let b := originalRawUUWholeX K g j
  let x := originalRawUUPuPairCoord K f g j
  let y := originalRawUUPuPairCoord K g f j
  let z := originalRawUUSharedPuRightImage K f g b
  let p := rawSameSideFstRing K false f (originalVFrameDiff f g) a
  let q := originalUUSharedRightLeg K f g b
  have hp : k p = x := (originalUUSharedToAlt_left K f g a).trans (originalUUSharedAltRead_X K f g j)
  have hq : k q = z := rfl
  have hprod : p * q = 1 :=
    originalRawUUIndependentProjection_X_recip K f g (originalVFrameDiff f g) (fun _ hx => hx) j hj
  have hm : x * z = 1 := by
    have h := congrArg k hprod
    rw [map_mul, map_one, hp, hq] at h
    exact h
  have hc : (originalRawUUPuPairEquiv K f g) x * y = 1 :=
    originalRawUUPuPairEquiv_changedRatio K f g j ((originalVFrameDiff_mem f g j).mp hj)
  have hy : originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j) = y :=
    originalUUSharedAltRead_X K g f j
  exact @originalUURight_reciprocal_read
    (OriginalRawUUPuPairRing K f g) (OriginalRawUUPuPairRing K g f)
    (originalUUSharedRightPairLocCommRing K f g) (originalUUSharedRightPairLocCommRing K g f)
    (originalRawUUPuPairEquiv K f g) x
    (originalRawUUSharedPuRightImage K f g (originalRawUUWholeX K g j)) y
    (originalRawUUPuAlternatePairRead K g f (originalRawUUWholeX K g j)) hm hc hy

private theorem originalUUOriginalCoordinates_ext (g : Fin 4 → Bool) {T : Type u} [CommRing T]
    (F G : OriginalRawFrameClosureRing K false g →+* T)
    (hC : ∀ a : FirstUProduct K, F (originalRawUUWholeC K g a) = G (originalRawUUWholeC K g a))
    (hX : ∀ j : Fin 4, F (originalRawUUWholeX K g j) = G (originalRawUUWholeX K g j)) : F = G := by
  let q : FirstOriginalReciprocalRawFour K →+* OriginalRawFrameClosureRing K false g :=
    ActualGraphCut.cutRead (wholeRawSameSideBaseDense K false g)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  exact originalUURight_recipient_ext (R := FirstUProduct K) (P := OriginalRawFrameClosureRing K false g) (T := T)
    q hq F G hC hX

theorem originalRawUUSharedPuEquiv_right_reads (f g : Fin 4 → Bool) :
    (originalRawUUPuPairEquiv K f g).toRingHom.comp (originalRawUUSharedPuRightImage K f g) =
      originalRawUUPuAlternatePairRead K g f := by
  let F : OriginalRawFrameClosureRing K false g →+* OriginalRawUUPuPairRing K g f :=
    (originalRawUUPuPairEquiv K f g).toRingHom.comp (originalRawUUSharedPuRightImage K f g)
  let G : OriginalRawFrameClosureRing K false g →+* OriginalRawUUPuPairRing K g f :=
    originalRawUUPuAlternatePairRead K g f
  have hC (a : FirstUProduct K) : F (originalRawUUWholeC K g a) = G (originalRawUUWholeC K g a) :=
    originalRawUUSharedPuRightImage_C K f g a
  have hX (j : Fin 4) : F (originalRawUUWholeX K g j) = G (originalRawUUWholeX K g j) := by
    by_cases hj : j ∈ originalVFrameDiff f g
    · exact originalRawUUSharedPuRightImage_X_recip K f g j hj
    · exact originalRawUUSharedPuRightImage_X_fixed K f g j hj
  exact originalUUOriginalCoordinates_ext K g F G hC hX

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

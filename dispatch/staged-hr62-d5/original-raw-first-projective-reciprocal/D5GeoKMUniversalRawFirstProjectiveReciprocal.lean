import D5GeoKMUniversalFirstFullWireFlipRaw

/-! First projective reciprocal before either first-wire quotient: change
only the first ratio by inversion, retaining X̂,Ŷ,Ẑ and the five b_i. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable (K : Type u) [Field K]

abbrev FirstRawProjectiveReciprocal := Localization.Away (firstFullWireRatio K)

def firstRawProjectiveRead : FirstUProduct K →+* FirstRawProjectiveReciprocal K := algebraMap _ _

def firstRawProjectiveInverse : FirstRawProjectiveReciprocal K :=
  IsLocalization.Away.invSelf (S := FirstRawProjectiveReciprocal K) (firstFullWireRatio K)

theorem firstRawProjective_ratio_mul_inverse :
    firstRawProjectiveRead K (firstFullWireRatio K) * firstRawProjectiveInverse K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstRawProjectiveReciprocal K) (firstFullWireRatio K)

theorem firstRawProjectiveInverse_isUnit : IsUnit (firstRawProjectiveInverse K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (firstRawProjective_ratio_mul_inverse K))

private theorem rawProjectiveFlip_ratio_unit :
    IsUnit (firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K)
      (firstFullWireRatio K)) := by
  rw [firstFullWireFlipRaw_ratio]
  exact firstRawProjectiveInverse_isUnit K

def firstRawProjectiveFlip : FirstRawProjectiveReciprocal K →+* FirstRawProjectiveReciprocal K :=
  IsLocalization.Away.lift (S := FirstRawProjectiveReciprocal K)
    (g := firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K))
    (firstFullWireRatio K) (rawProjectiveFlip_ratio_unit K)

theorem firstRawProjectiveFlip_read (a : FirstUProduct K) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K a) =
      firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K) a :=
  IsLocalization.Away.lift_eq (S := FirstRawProjectiveReciprocal K)
    (g := firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K))
    (firstFullWireRatio K) (rawProjectiveFlip_ratio_unit K) a

theorem firstRawProjectiveFlip_ratio :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K)) = firstRawProjectiveInverse K := by
  rw [firstRawProjectiveFlip_read, firstFullWireFlipRaw_ratio]

theorem firstRawProjectiveFlip_inverse :
    firstRawProjectiveFlip K (firstRawProjectiveInverse K) = firstRawProjectiveRead K (firstFullWireRatio K) := by
  have h := congrArg (firstRawProjectiveFlip K) (firstRawProjective_ratio_mul_inverse K)
  change firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K) *
    firstRawProjectiveInverse K) = firstRawProjectiveFlip K 1 at h
  rw [map_mul, map_one, firstRawProjectiveFlip_ratio] at h
  exact (firstRawProjectiveInverse_isUnit K).mul_left_cancel
    (h.trans ((mul_comm _ _).trans (firstRawProjective_ratio_mul_inverse K)).symm)

theorem firstRawProjectiveFlip_scalar (a : K) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (MvPolynomial.C a))) =
      firstRawProjectiveRead K (MvPolynomial.C (MvPolynomial.C a)) := by
  rw [firstRawProjectiveFlip_read, firstFullWireFlipRaw_scalar]

theorem firstRawProjectiveFlip_Z :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUZ K))) =
      firstRawProjectiveRead K (MvPolynomial.C (oldUZ K)) := by
  rw [firstRawProjectiveFlip_read, firstFullWireFlipRaw_Z]

theorem firstRawProjectiveFlip_root (j : Fin 5) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j))) =
      firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j)) := by
  rw [firstRawProjectiveFlip_read, firstFullWireFlipRaw_root]

theorem firstRawProjectiveFlip_XY (j : Bool) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.X j)) =
      firstRawProjectiveRead K (MvPolynomial.X j) := by
  rw [firstRawProjectiveFlip_read, firstFullWireFlipRaw_X]

private theorem rawFirstAmbient_ext {R : Type v} [CommRing R] (f g : FirstUProduct K →+* R)
    (hScalar : ∀ a : K, f (MvPolynomial.C (MvPolynomial.C a)) = g (MvPolynomial.C (MvPolynomial.C a)))
    (hRatio : f (firstFullWireRatio K) = g (firstFullWireRatio K))
    (hZ : f (MvPolynomial.C (oldUZ K)) = g (MvPolynomial.C (oldUZ K)))
    (hRoot : ∀ j : Fin 5, f (MvPolynomial.C (oldURoot K j)) = g (MvPolynomial.C (oldURoot K j)))
    (hXY : ∀ j : Bool, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g := by
  have hCoeff : f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
      g.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
    apply MvPolynomial.ringHom_ext
    · exact hScalar
    · intro j
      cases j with
      | v => exact hRatio
      | z => exact hZ
      | root k => exact hRoot k
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hCoeff a
  · exact hXY

theorem firstRawProjectiveFlip_roundtrip :
    (firstRawProjectiveFlip K).comp (firstRawProjectiveFlip K) = RingHom.id (FirstRawProjectiveReciprocal K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  change (firstRawProjectiveFlip K).comp ((firstRawProjectiveFlip K).comp (firstRawProjectiveRead K)) =
    firstRawProjectiveRead K
  apply rawFirstAmbient_ext K
  · intro a
    change firstRawProjectiveFlip K (firstRawProjectiveFlip K (firstRawProjectiveRead K
      (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [firstRawProjectiveFlip_scalar, firstRawProjectiveFlip_scalar]
  · change firstRawProjectiveFlip K (firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K))) = _
    rw [firstRawProjectiveFlip_ratio, firstRawProjectiveFlip_inverse]
  · change firstRawProjectiveFlip K (firstRawProjectiveFlip K (firstRawProjectiveRead K
      (MvPolynomial.C (oldUZ K)))) = _
    rw [firstRawProjectiveFlip_Z, firstRawProjectiveFlip_Z]
  · intro j
    change firstRawProjectiveFlip K (firstRawProjectiveFlip K (firstRawProjectiveRead K
      (MvPolynomial.C (oldURoot K j)))) = _
    rw [firstRawProjectiveFlip_root, firstRawProjectiveFlip_root]
  · intro j
    change firstRawProjectiveFlip K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.X j))) = _
    rw [firstRawProjectiveFlip_XY, firstRawProjectiveFlip_XY]

def firstRawProjectiveReciprocalEquiv :
    FirstRawProjectiveReciprocal K ≃+* FirstRawProjectiveReciprocal K :=
  RingEquiv.ofRingHom (firstRawProjectiveFlip K) (firstRawProjectiveFlip K)
    (firstRawProjectiveFlip_roundtrip K) (firstRawProjectiveFlip_roundtrip K)

#print axioms firstRawProjectiveFlip_ratio
#print axioms firstRawProjectiveFlip_inverse
#print axioms firstRawProjectiveFlip_scalar
#print axioms firstRawProjectiveFlip_Z
#print axioms firstRawProjectiveFlip_root
#print axioms firstRawProjectiveFlip_XY
#print axioms firstRawProjectiveReciprocalEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

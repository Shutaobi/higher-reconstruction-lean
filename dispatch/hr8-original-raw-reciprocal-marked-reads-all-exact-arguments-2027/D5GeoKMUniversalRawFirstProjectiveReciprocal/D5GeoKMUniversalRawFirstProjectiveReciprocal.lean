import D5GeoKMUniversalFirstFullWireFlipRaw
import D5GeoKMRawAmbientPolynomialCoefficientAway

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

private abbrev FirstRawBaseReciprocal := Localization.Away (oldUV K)

private def firstRawBaseRead : OldUBase K →+* FirstRawBaseReciprocal K := algebraMap _ _

private def firstRawBaseInverse : FirstRawBaseReciprocal K :=
  IsLocalization.Away.invSelf (S := FirstRawBaseReciprocal K) (oldUV K)

private theorem firstRawBase_inverse_mul :
    firstRawBaseRead K (oldUV K) * firstRawBaseInverse K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstRawBaseReciprocal K) (oldUV K)

private def firstRawBase_flipVar : OldUParam → FirstRawBaseReciprocal K
  | .v => firstRawBaseInverse K
  | .z => firstRawBaseRead K (oldUZ K)
  | .root j => firstRawBaseRead K (oldURoot K j)

private def firstRawBase_flipPolynomial : OldUBase K →+* FirstRawBaseReciprocal K :=
  MvPolynomial.eval₂Hom ((firstRawBaseRead K).comp MvPolynomial.C) (firstRawBase_flipVar K)

private theorem firstRawBase_flipPolynomial_unit :
    IsUnit (firstRawBase_flipPolynomial K (oldUV K)) := by
  have h : firstRawBase_flipPolynomial K (oldUV K) = firstRawBaseInverse K :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [h]
  exact isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (firstRawBase_inverse_mul K))

private def firstRawBaseFlip : FirstRawBaseReciprocal K →+* FirstRawBaseReciprocal K :=
  IsLocalization.Away.lift (S := FirstRawBaseReciprocal K) (g := firstRawBase_flipPolynomial K)
    (oldUV K) (firstRawBase_flipPolynomial_unit K)

private theorem firstRawBaseFlip_read (a : OldUBase K) :
    firstRawBaseFlip K (firstRawBaseRead K a) = firstRawBase_flipPolynomial K a :=
  IsLocalization.Away.lift_eq (S := FirstRawBaseReciprocal K) (g := firstRawBase_flipPolynomial K)
    (oldUV K) (firstRawBase_flipPolynomial_unit K) a

private theorem firstRawBaseFlip_ratio :
    firstRawBaseFlip K (firstRawBaseRead K (oldUV K)) = firstRawBaseInverse K := by
  rw [firstRawBaseFlip_read]
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstRawBaseFlip_scalar (a : K) :
    firstRawBaseFlip K (firstRawBaseRead K (MvPolynomial.C a)) = firstRawBaseRead K (MvPolynomial.C a) := by
  rw [firstRawBaseFlip_read]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem firstRawBaseFlip_Z :
    firstRawBaseFlip K (firstRawBaseRead K (oldUZ K)) = firstRawBaseRead K (oldUZ K) := by
  rw [firstRawBaseFlip_read]
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstRawBaseFlip_root (j : Fin 5) :
    firstRawBaseFlip K (firstRawBaseRead K (oldURoot K j)) = firstRawBaseRead K (oldURoot K j) := by
  rw [firstRawBaseFlip_read]
  exact MvPolynomial.eval₂Hom_X' _ _ _

private def firstRawVPresentation :
    FirstRawProjectiveReciprocal K ≃+* MvPolynomial Bool (FirstRawBaseReciprocal K) :=
  RawAmbientCoeffAway.equiv (S := FirstRawBaseReciprocal K) Bool (oldUV K)

private theorem firstRawVPresentation_read (a : FirstUProduct K) :
    firstRawVPresentation K (firstRawProjectiveRead K a) = MvPolynomial.map (firstRawBaseRead K) a :=
  RawAmbientCoeffAway.equiv_read (S := FirstRawBaseReciprocal K) Bool (oldUV K) a

private theorem firstRawVPresentation_inverse :
    firstRawVPresentation K (firstRawProjectiveInverse K) = MvPolynomial.C (firstRawBaseInverse K) := by
  let E := firstRawVPresentation K
  let v : MvPolynomial Bool (FirstRawBaseReciprocal K) := MvPolynomial.C (firstRawBaseRead K (oldUV K))
  let i : MvPolynomial Bool (FirstRawBaseReciprocal K) := MvPolynomial.C (firstRawBaseInverse K)
  have hv : IsUnit v := IsUnit.map MvPolynomial.C
    (IsLocalization.Away.algebraMap_isUnit (S := FirstRawBaseReciprocal K) (oldUV K))
  have h₁ : v * E (firstRawProjectiveInverse K) = 1 := by
    have h := congrArg E (firstRawProjective_ratio_mul_inverse K)
    change E (firstRawProjectiveRead K (firstFullWireRatio K) * firstRawProjectiveInverse K) = E 1 at h
    rw [map_mul, map_one] at h
    change firstRawVPresentation K (firstRawProjectiveRead K (MvPolynomial.C (oldUV K))) *
      E (firstRawProjectiveInverse K) = 1 at h
    rw [firstRawVPresentation_read, MvPolynomial.map_C] at h
    exact h
  have h₂ : v * i = 1 := by
    have h := congrArg (MvPolynomial.C : FirstRawBaseReciprocal K →+* MvPolynomial Bool (FirstRawBaseReciprocal K))
      (firstRawBase_inverse_mul K)
    change (MvPolynomial.C : FirstRawBaseReciprocal K →+* MvPolynomial Bool (FirstRawBaseReciprocal K))
      (firstRawBaseRead K (oldUV K) * firstRawBaseInverse K) = MvPolynomial.C 1 at h
    rw [map_mul, map_one] at h
    exact h
  exact hv.mul_left_cancel (h₁.trans h₂.symm)

def firstRawProjectiveFlip : FirstRawProjectiveReciprocal K →+* FirstRawProjectiveReciprocal K :=
  (firstRawVPresentation K).symm.toRingHom.comp ((MvPolynomial.map (firstRawBaseFlip K)).comp
    (firstRawVPresentation K).toRingHom)

private theorem firstRawProjectiveFlip_presentation (a : FirstRawProjectiveReciprocal K) :
    firstRawVPresentation K (firstRawProjectiveFlip K a) =
      MvPolynomial.map (firstRawBaseFlip K) (firstRawVPresentation K a) :=
  (firstRawVPresentation K).apply_symm_apply _

theorem firstRawProjectiveFlip_ratio :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K)) = firstRawProjectiveInverse K := by
  apply (firstRawVPresentation K).injective
  change firstRawVPresentation K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUV K)))) = _
  simp only [firstRawProjectiveFlip_presentation, firstRawVPresentation_read, MvPolynomial.map_C,
    firstRawBaseFlip_ratio, firstRawVPresentation_inverse]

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
  apply (firstRawVPresentation K).injective
  simp only [firstRawProjectiveFlip_presentation, firstRawVPresentation_read, MvPolynomial.map_C,
    firstRawBaseFlip_scalar]

theorem firstRawProjectiveFlip_Z :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUZ K))) =
      firstRawProjectiveRead K (MvPolynomial.C (oldUZ K)) := by
  apply (firstRawVPresentation K).injective
  simp only [firstRawProjectiveFlip_presentation, firstRawVPresentation_read, MvPolynomial.map_C,
    firstRawBaseFlip_Z]

theorem firstRawProjectiveFlip_root (j : Fin 5) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j))) =
      firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j)) := by
  apply (firstRawVPresentation K).injective
  simp only [firstRawProjectiveFlip_presentation, firstRawVPresentation_read, MvPolynomial.map_C,
    firstRawBaseFlip_root]

theorem firstRawProjectiveFlip_XY (j : Bool) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.X j)) =
      firstRawProjectiveRead K (MvPolynomial.X j) := by
  apply (firstRawVPresentation K).injective
  simp only [firstRawProjectiveFlip_presentation, firstRawVPresentation_read, MvPolynomial.map_X]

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

theorem firstRawProjectiveFlip_read (a : FirstUProduct K) :
    firstRawProjectiveFlip K (firstRawProjectiveRead K a) =
      firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K) a := by
  let f := (firstRawProjectiveFlip K).comp (firstRawProjectiveRead K)
  let g := firstFullWireFlipRaw K (firstRawProjectiveRead K) (firstRawProjectiveInverse K)
  have h : f = g := by
    apply rawFirstAmbient_ext (R := FirstRawProjectiveReciprocal K) K f g
    · intro b
      change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (MvPolynomial.C b))) =
        g (MvPolynomial.C (MvPolynomial.C b))
      rw [firstRawProjectiveFlip_scalar]
      exact (firstFullWireFlipRaw_scalar K (firstRawProjectiveRead K) (firstRawProjectiveInverse K) b).symm
    · change firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K)) =
        g (firstFullWireRatio K)
      rw [firstRawProjectiveFlip_ratio]
      exact (firstFullWireFlipRaw_ratio K (firstRawProjectiveRead K) (firstRawProjectiveInverse K)).symm
    · change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUZ K))) =
        g (MvPolynomial.C (oldUZ K))
      rw [firstRawProjectiveFlip_Z]
      exact (firstFullWireFlipRaw_Z K (firstRawProjectiveRead K) (firstRawProjectiveInverse K)).symm
    · intro j
      change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j))) =
        g (MvPolynomial.C (oldURoot K j))
      rw [firstRawProjectiveFlip_root]
      exact (firstFullWireFlipRaw_root K (firstRawProjectiveRead K) (firstRawProjectiveInverse K) j).symm
    · intro j
      change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.X j)) = g (MvPolynomial.X j)
      rw [firstRawProjectiveFlip_XY]
      exact (firstFullWireFlipRaw_X K (firstRawProjectiveRead K) (firstRawProjectiveInverse K) j).symm
  exact DFunLike.congr_fun h a

theorem firstRawProjectiveFlip_roundtrip :
    (firstRawProjectiveFlip K).comp (firstRawProjectiveFlip K) = RingHom.id (FirstRawProjectiveReciprocal K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  change (firstRawProjectiveFlip K).comp ((firstRawProjectiveFlip K).comp (firstRawProjectiveRead K)) =
    firstRawProjectiveRead K
  apply rawFirstAmbient_ext (R := FirstRawProjectiveReciprocal K) K
    ((firstRawProjectiveFlip K).comp ((firstRawProjectiveFlip K).comp (firstRawProjectiveRead K)))
    (firstRawProjectiveRead K)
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

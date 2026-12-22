import D5GeoKMUniversalRawFirstProjectiveReciprocal
import D5GeoKMUniversalOriginalRawFrameDenseComparison

/-! Read the two actual original first affine chart evaluations on the
same raw reciprocal ambient before the wire quotient. Lift on the small
base coefficient localization and retain literal X̂,Ŷ, so this does not
build a new quotient or use a non-flat base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

private abbrev OriginalRawReciprocalCoefficient := Localization.Away (oldUV K)

private def originalRawReciprocalCoefficientRead (f : FirstUProduct K →+* OldVDenseU K)
    (hf : IsUnit (f (firstFullWireRatio K))) : OriginalRawReciprocalCoefficient K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := OriginalRawReciprocalCoefficient K)
    (g := f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K)) (oldUV K) hf

private theorem originalRawReciprocalCoefficientRead_base (f : FirstUProduct K →+* OldVDenseU K)
    (hf : IsUnit (f (firstFullWireRatio K))) (a : OldUBase K) :
    originalRawReciprocalCoefficientRead K f hf
      (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K) a) = f (MvPolynomial.C a) :=
  IsLocalization.Away.lift_eq (S := OriginalRawReciprocalCoefficient K)
    (g := f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K)) (oldUV K) hf a

private def oldCommonRawPresentation :
    FirstRawProjectiveReciprocal K ≃+* MvPolynomial Bool (OriginalRawReciprocalCoefficient K) :=
  RawAmbientCoeffAway.equiv (S := OriginalRawReciprocalCoefficient K) Bool (oldUV K)

private theorem oldCommonRawPresentation_read (a : FirstUProduct K) :
    oldCommonRawPresentation K (firstRawProjectiveRead K a) =
      MvPolynomial.map (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K)) a :=
  RawAmbientCoeffAway.equiv_read (S := OriginalRawReciprocalCoefficient K) Bool (oldUV K) a

private def originalRawFirstReciprocalRead (f : FirstUProduct K →+* OldVDenseU K)
    (hf : IsUnit (f (firstFullWireRatio K))) : FirstRawProjectiveReciprocal K →+* OldVDenseU K :=
  (MvPolynomial.eval₂Hom (originalRawReciprocalCoefficientRead K f hf)
    (fun j : Bool => f (MvPolynomial.X j))).comp (oldCommonRawPresentation K).toRingHom

private theorem originalRawFirstReciprocalRead_base (f : FirstUProduct K →+* OldVDenseU K)
    (hf : IsUnit (f (firstFullWireRatio K))) (a : FirstUProduct K) :
    originalRawFirstReciprocalRead K f hf (firstRawProjectiveRead K a) = f a := by
  let g : MvPolynomial Bool (OriginalRawReciprocalCoefficient K) →+* OldVDenseU K :=
    MvPolynomial.eval₂Hom (originalRawReciprocalCoefficientRead K f hf) (fun j => f (MvPolynomial.X j))
  have h : g.comp (MvPolynomial.map (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K))) = f := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change g (MvPolynomial.map (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K))
        (MvPolynomial.C b)) = f (MvPolynomial.C b)
      rw [MvPolynomial.map_C]
      have hC : g (MvPolynomial.C (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K) b)) =
          originalRawReciprocalCoefficientRead K f hf (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K) b) :=
        MvPolynomial.eval₂Hom_C _ _ _
      rw [hC, originalRawReciprocalCoefficientRead_base]
    · intro j
      change g (MvPolynomial.map (algebraMap (OldUBase K) (OriginalRawReciprocalCoefficient K))
        (MvPolynomial.X j)) = f (MvPolynomial.X j)
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  change g (oldCommonRawPresentation K (firstRawProjectiveRead K a)) = f a
  rw [oldCommonRawPresentation_read]
  exact DFunLike.congr_fun h a

private theorem originalRawUCommon_ratio_isUnit :
    IsUnit (firstOriginalUCommon K (firstFullWireRatio K)) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (firstOriginalCommon_UV K))

private theorem originalRawVCommon_ratio_isUnit :
    IsUnit (firstOriginalVCommon K (firstFullWireRatio K)) :=
  isUnit_of_mul_eq_one _ _ (firstOriginalCommon_UV K)

def originalRawUFirstReciprocalRead : FirstRawProjectiveReciprocal K →+* OldVDenseU K :=
  originalRawFirstReciprocalRead K (firstOriginalUCommon K) (originalRawUCommon_ratio_isUnit K)

def originalRawVFirstReciprocalRead : FirstRawProjectiveReciprocal K →+* OldVDenseU K :=
  originalRawFirstReciprocalRead K (firstOriginalVCommon K) (originalRawVCommon_ratio_isUnit K)

theorem originalRawUFirstReciprocalRead_base (a : FirstUProduct K) :
    originalRawUFirstReciprocalRead K (firstRawProjectiveRead K a) = firstOriginalUCommon K a :=
  originalRawFirstReciprocalRead_base K (firstOriginalUCommon K) (originalRawUCommon_ratio_isUnit K) a

theorem originalRawVFirstReciprocalRead_base (a : FirstUProduct K) :
    originalRawVFirstReciprocalRead K (firstRawProjectiveRead K a) = firstOriginalVCommon K a :=
  originalRawFirstReciprocalRead_base K (firstOriginalVCommon K) (originalRawVCommon_ratio_isUnit K) a

private theorem originalRawVFirstReciprocalRead_inverse :
    originalRawVFirstReciprocalRead K (firstRawProjectiveInverse K) =
      firstOriginalUCommon K (firstFullWireRatio K) := by
  let g := originalRawVFirstReciprocalRead K
  have h := congrArg g (firstRawProjective_ratio_mul_inverse K)
  change g (firstRawProjectiveRead K (firstFullWireRatio K) * firstRawProjectiveInverse K) = g 1 at h
  rw [map_mul, map_one] at h
  change originalRawVFirstReciprocalRead K (firstRawProjectiveRead K (firstFullWireRatio K)) *
    originalRawVFirstReciprocalRead K (firstRawProjectiveInverse K) = 1 at h
  rw [originalRawVFirstReciprocalRead_base] at h
  exact (originalRawVCommon_ratio_isUnit K).mul_left_cancel (h.trans (firstOriginalCommon_UV K).symm)

theorem originalRawFirstReciprocal_same_read :
    (originalRawVFirstReciprocalRead K).comp (firstRawProjectiveFlip K) = originalRawUFirstReciprocalRead K := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  let f := (originalRawVFirstReciprocalRead K).comp ((firstRawProjectiveFlip K).comp (firstRawProjectiveRead K))
  let g := (originalRawUFirstReciprocalRead K).comp (firstRawProjectiveRead K)
  let α := originalRawVFirstReciprocalRead K
  let β := originalRawUFirstReciprocalRead K
  let r := firstRawProjectiveRead K
  let σ := firstRawProjectiveFlip K
  change f = g
  have hC : f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
      g.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change α (σ (r (MvPolynomial.C (MvPolynomial.C a)))) = β (r (MvPolynomial.C (MvPolynomial.C a)))
      rw [firstRawProjectiveFlip_scalar, originalRawVFirstReciprocalRead_base, originalRawUFirstReciprocalRead_base]
      exact ((DFunLike.congr_fun (firstOriginalCommon_raw_reciprocal K)
        (MvPolynomial.C (MvPolynomial.C a))).trans
        (firstFullWireFlipRaw_scalar K (firstOriginalVCommon K) (firstOriginalUCommon K (firstFullWireRatio K)) a)).symm
    · intro j
      cases j with
      | v =>
        change α (σ (r (firstFullWireRatio K))) = β (r (firstFullWireRatio K))
        rw [firstRawProjectiveFlip_ratio, originalRawVFirstReciprocalRead_inverse,
          originalRawUFirstReciprocalRead_base]
      | z =>
        change α (σ (r (MvPolynomial.C (oldUZ K)))) = β (r (MvPolynomial.C (oldUZ K)))
        rw [firstRawProjectiveFlip_Z, originalRawVFirstReciprocalRead_base, originalRawUFirstReciprocalRead_base]
        exact (firstOriginalCommon_Z K).symm
      | root b =>
        change α (σ (r (MvPolynomial.C (oldURoot K b)))) = β (r (MvPolynomial.C (oldURoot K b)))
        rw [firstRawProjectiveFlip_root, originalRawVFirstReciprocalRead_base, originalRawUFirstReciprocalRead_base]
        exact (firstOriginalCommon_root K b).symm
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hC a
  · intro j
    change α (σ (r (MvPolynomial.X j))) = β (r (MvPolynomial.X j))
    rw [firstRawProjectiveFlip_XY, originalRawVFirstReciprocalRead_base, originalRawUFirstReciprocalRead_base]
    cases j
    · exact (firstOriginalCommon_X K).symm
    · exact (firstOriginalCommon_Y K).symm

#print axioms originalRawUFirstReciprocalRead_base
#print axioms originalRawVFirstReciprocalRead_base
#print axioms originalRawFirstReciprocal_same_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

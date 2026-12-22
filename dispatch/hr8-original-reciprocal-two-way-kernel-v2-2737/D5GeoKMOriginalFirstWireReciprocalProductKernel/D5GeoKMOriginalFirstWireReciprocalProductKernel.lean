import D5GeoKMUniversalRawFirstProjectiveMarkedFourReciprocal
import D5GeoKMUniversalFirstFullWireOverlapEquiv

/-! The genuinely independent first-wire quotient on either side of
the raw reciprocal overlap. This is a kernel comparison in the
original smaller product ambient, not just a graph cut comparison
after passing to the old dense target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

def originalRawFirstToWireU : FirstRawProjectiveReciprocal K →+* FullFirstUReciprocal K :=
  IsLocalization.Away.lift (S := FirstRawProjectiveReciprocal K) (g := fullFirstURawRead K) (firstFullWireRatio K)
    (IsLocalization.Away.algebraMap_isUnit (S := FullFirstUReciprocal K) (fullFirstURatio K))

def originalRawFirstToWireV : FirstRawProjectiveReciprocal K →+* FullFirstVReciprocal K :=
  IsLocalization.Away.lift (S := FirstRawProjectiveReciprocal K) (g := fullFirstVRawRead K) (firstFullWireRatio K)
    (IsLocalization.Away.algebraMap_isUnit (S := FullFirstVReciprocal K) (fullFirstVRatio K))

theorem originalRawFirstToWireU_raw (a : FirstUProduct K) :
    originalRawFirstToWireU K (firstRawProjectiveRead K a) = fullFirstURawRead K a :=
  IsLocalization.Away.lift_eq _ _ _

theorem originalRawFirstToWireV_raw (a : FirstUProduct K) :
    originalRawFirstToWireV K (firstRawProjectiveRead K a) = fullFirstVRawRead K a :=
  IsLocalization.Away.lift_eq _ _ _

private theorem originalRawFirstToWireV_inverse :
    originalRawFirstToWireV K (firstRawProjectiveInverse K) = fullFirstVInverse K := by
  have hm := congrArg (originalRawFirstToWireV K) (firstRawProjective_ratio_mul_inverse K)
  change originalRawFirstToWireV K (firstRawProjectiveRead K (firstFullWireRatio K) * firstRawProjectiveInverse K) =
    originalRawFirstToWireV K 1 at hm
  rw [map_mul, map_one, originalRawFirstToWireV_raw] at hm
  have hu : IsUnit (fullFirstVRawRead K (firstFullWireRatio K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := FullFirstVReciprocal K) (fullFirstVRatio K)
  exact hu.mul_left_cancel (hm.trans (fullFirstV_mul_inverse K).symm)

private def originalRawFlipThenWireV : FirstRawProjectiveReciprocal K →+* FullFirstVReciprocal K :=
  (originalRawFirstToWireV K).comp (firstRawProjectiveFlip K)

private def originalRawWireUThenFlip : FirstRawProjectiveReciprocal K →+* FullFirstVReciprocal K :=
  (actualFirstFullWireOverlapEquiv K).toRingHom.comp (originalRawFirstToWireU K)

private theorem originalRawFirstWire_reciprocal_coeff :
    ((originalRawFlipThenWireV K).comp (firstRawProjectiveRead K)).comp
      (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
    ((originalRawWireUThenFlip K).comp (firstRawProjectiveRead K)).comp
      (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalRawFirstToWireV K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (MvPolynomial.C a)))) =
      actualFirstFullWireOverlapEquiv K (originalRawFirstToWireU K (firstRawProjectiveRead K (MvPolynomial.C (MvPolynomial.C a))))
    rw [firstRawProjectiveFlip_scalar, originalRawFirstToWireV_raw, originalRawFirstToWireU_raw,
      actualFirstFullWireOverlapEquiv_scalar]
  · intro i
    cases i with
    | v =>
        change originalRawFirstToWireV K (firstRawProjectiveFlip K (firstRawProjectiveRead K (firstFullWireRatio K))) =
          actualFirstFullWireOverlapEquiv K (originalRawFirstToWireU K (firstRawProjectiveRead K (firstFullWireRatio K)))
        rw [firstRawProjectiveFlip_ratio, originalRawFirstToWireV_inverse, originalRawFirstToWireU_raw,
          actualFirstFullWireOverlapEquiv_ratio]
    | z =>
        change originalRawFirstToWireV K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUZ K)))) =
          actualFirstFullWireOverlapEquiv K (originalRawFirstToWireU K (firstRawProjectiveRead K (MvPolynomial.C (oldUZ K))))
        rw [firstRawProjectiveFlip_Z, originalRawFirstToWireV_raw, originalRawFirstToWireU_raw,
          actualFirstFullWireOverlapEquiv_Z]
    | root j =>
        change originalRawFirstToWireV K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j)))) =
          actualFirstFullWireOverlapEquiv K (originalRawFirstToWireU K (firstRawProjectiveRead K (MvPolynomial.C (oldURoot K j))))
        rw [firstRawProjectiveFlip_root, originalRawFirstToWireV_raw, originalRawFirstToWireU_raw,
          actualFirstFullWireOverlapEquiv_root]

theorem originalRawFirstWire_reciprocal_projection_square :
    (originalRawFirstToWireV K).comp (firstRawProjectiveFlip K) =
      (actualFirstFullWireOverlapEquiv K).toRingHom.comp (originalRawFirstToWireU K) := by
  change originalRawFlipThenWireV K = originalRawWireUThenFlip K
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun (originalRawFirstWire_reciprocal_coeff K) a
  · intro j
    change originalRawFirstToWireV K (firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.X j))) =
      actualFirstFullWireOverlapEquiv K (originalRawFirstToWireU K (firstRawProjectiveRead K (MvPolynomial.X j)))
    rw [firstRawProjectiveFlip_XY, originalRawFirstToWireV_raw, originalRawFirstToWireU_raw,
      actualFirstFullWireOverlapEquiv_XY]

theorem originalRawFirstWire_reciprocal_kernel_comap :
    (RingHom.ker (originalRawFirstToWireV K)).comap (firstRawProjectiveFlip K) =
      RingHom.ker (originalRawFirstToWireU K) := by
  rw [RingHom.comap_ker, originalRawFirstWire_reciprocal_projection_square]
  have h : Function.Injective (actualFirstFullWireOverlapEquiv K).toRingHom :=
    (actualFirstFullWireOverlapEquiv K).injective
  exact RingHom.ker_comp_of_injective (originalRawFirstToWireU K) h

theorem originalRawFirstWire_reciprocal_kernel_map :
    (RingHom.ker (originalRawFirstToWireU K)).map (firstRawProjectiveFlip K) =
      RingHom.ker (originalRawFirstToWireV K) := by
  rw [← originalRawFirstWire_reciprocal_kernel_comap]
  exact Ideal.map_comap_of_surjective (firstRawProjectiveFlip K) (firstRawProjectiveReciprocalEquiv K).surjective _

abbrev FirstWireUReciprocalProduct := MvPolynomial (Fin 4) (FullFirstUReciprocal K)
abbrev FirstWireVReciprocalProduct := MvPolynomial (Fin 4) (FullFirstVReciprocal K)

def originalRawFirstWireReciprocalProductToU :
    FirstRawReciprocalFourAmbient K →+* FirstWireUReciprocalProduct K :=
  MvPolynomial.map (originalRawFirstToWireU K)

def originalRawFirstWireReciprocalProductToV :
    FirstRawReciprocalFourAmbient K →+* FirstWireVReciprocalProduct K :=
  MvPolynomial.map (originalRawFirstToWireV K)

theorem originalRawFirstWire_reciprocal_product_square :
    (originalRawFirstWireReciprocalProductToV K).comp (firstRawReciprocalFourEquiv K).toRingHom =
      (MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom).comp (originalRawFirstWireReciprocalProductToU K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map (originalRawFirstToWireV K) (firstRawReciprocalFourFlip K (MvPolynomial.C a)) =
      MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom
        (MvPolynomial.map (originalRawFirstToWireU K) (MvPolynomial.C a))
    rw [firstRawReciprocalFourFlip_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun (originalRawFirstWire_reciprocal_projection_square K) a)
  · intro j
    change MvPolynomial.map (originalRawFirstToWireV K) (firstRawReciprocalFourFlip K (MvPolynomial.X j)) =
      MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom
        (MvPolynomial.map (originalRawFirstToWireU K) (MvPolynomial.X j))
    rw [firstRawReciprocalFourFlip_X, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]

#print axioms originalRawFirstWire_reciprocal_projection_square
#print axioms originalRawFirstWire_reciprocal_kernel_comap
#print axioms originalRawFirstWire_reciprocal_kernel_map
#print axioms originalRawFirstWire_reciprocal_product_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

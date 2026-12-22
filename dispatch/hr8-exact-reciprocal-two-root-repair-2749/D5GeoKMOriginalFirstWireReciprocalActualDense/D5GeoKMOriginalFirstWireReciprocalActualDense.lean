import D5GeoKMOriginalFirstWireReciprocalCoefficientFactor
import D5GeoKMUniversalOriginalRawReciprocalFourFrameKernel

/-! All four marked ratios are the same actual dense functions after
the U and V coefficient quotient. Thus each smaller product read
recovers its own original raw reciprocal graph evaluation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalFirstWireUReciprocalActualFrameDense (f : Fin 4 → Bool) : FirstWireUReciprocalProduct K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (originalFirstWireUReciprocalActualCoefficient K)
    (fun j => exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip f) j))

def originalFirstWireVReciprocalActualFrameDense (f : Fin 4 → Bool) : FirstWireVReciprocalProduct K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (originalFirstWireVReciprocalActualCoefficient K)
    (fun j => exactOldVDenseURead K (actualOriginalVFrameVar K f j))

theorem originalFirstWireUReciprocalActualFrameDense_factor (f : Fin 4 → Bool) :
    (originalFirstWireUReciprocalActualFrameDense K f).comp (originalRawFirstWireReciprocalProductToU K) =
      originalRawReciprocalUFrameDense K f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalFirstWireUReciprocalActualFrameDense K f
        (MvPolynomial.map (originalRawFirstToWireU K) (MvPolynomial.C a)) =
      originalRawReciprocalUFrameDense K f (MvPolynomial.C a)
    simp only [MvPolynomial.map_C, originalFirstWireUReciprocalActualFrameDense, originalRawReciprocalUFrameDense,
      MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun (originalFirstWireUReciprocalActualCoefficient_factor K) a
  · intro j
    change originalFirstWireUReciprocalActualFrameDense K f
        (MvPolynomial.map (originalRawFirstToWireU K) (MvPolynomial.X j)) =
      originalRawReciprocalUFrameDense K f (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    simp only [originalFirstWireUReciprocalActualFrameDense, originalRawReciprocalUFrameDense, MvPolynomial.eval₂Hom_X']

omit [CharZero K] in
theorem originalFirstWireVReciprocalActualFrameDense_factor (f : Fin 4 → Bool) :
    (originalFirstWireVReciprocalActualFrameDense K f).comp (originalRawFirstWireReciprocalProductToV K) =
      originalRawReciprocalVFrameDense K f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalFirstWireVReciprocalActualFrameDense K f
        (MvPolynomial.map (originalRawFirstToWireV K) (MvPolynomial.C a)) =
      originalRawReciprocalVFrameDense K f (MvPolynomial.C a)
    simp only [MvPolynomial.map_C, originalFirstWireVReciprocalActualFrameDense, originalRawReciprocalVFrameDense,
      MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun (originalFirstWireVReciprocalActualCoefficient_factor K) a
  · intro j
    change originalFirstWireVReciprocalActualFrameDense K f
        (MvPolynomial.map (originalRawFirstToWireV K) (MvPolynomial.X j)) =
      originalRawReciprocalVFrameDense K f (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    simp only [originalFirstWireVReciprocalActualFrameDense, originalRawReciprocalVFrameDense, MvPolynomial.eval₂Hom_X']

#print axioms originalFirstWireUReciprocalActualFrameDense_factor
#print axioms originalFirstWireVReciprocalActualFrameDense_factor

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

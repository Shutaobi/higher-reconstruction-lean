import D5GeoKMGraphCutSurjectiveNormalization
import D5GeoKMUniversalOriginalRawWholeUToCommonComparison

/-! Normalize the entire u-frame graph to its same genuine old u
wire chart, *without* inverting P_u, V, or any residual coordinate.
This gives the literal lower coefficient projection on every
original sufficiently marked raw affine graph cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalWholeUNormalizedAmbient := MvPolynomial (Fin 4) (OldUChart K)

local instance originalWholeUNormalizedAmbientRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance originalWholeUNormalizedSourceRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalWholeUNormalizedMap : FirstOriginalReciprocalRawFour K →+* OriginalWholeUNormalizedAmbient K :=
  MvPolynomial.map (firstURawToChart K)

omit [CharZero K] in
private theorem originalWholeUNormalizedMap_surjective : Function.Surjective (originalWholeUNormalizedMap K) :=
  MvPolynomial.map_surjective (firstURawToChart K) (firstURawToChart_surjective K)

def originalWholeUNormalizedCoefficient : OldUChart K →+* OldVDenseU K :=
  (exactSixthVToOldVDenseU K).comp (universalSixthChartRead K)

def originalWholeUNormalizedGraphRead (f : Fin 4 → Bool) : OriginalWholeUNormalizedAmbient K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (originalWholeUNormalizedCoefficient K)
    (fun j => exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip f) j))

private theorem originalWholeUNormalizedGraphRead_C (f : Fin 4 → Bool) (a : OldUChart K) :
    originalWholeUNormalizedGraphRead K f (MvPolynomial.C a) = originalWholeUNormalizedCoefficient K a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem originalWholeUNormalizedGraphRead_X (f : Fin 4 → Bool) (j : Fin 4) :
    originalWholeUNormalizedGraphRead K f (MvPolynomial.X j) =
      exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip f) j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalWholeUNormalizedGraphRead_comp (f : Fin 4 → Bool) :
    (originalWholeUNormalizedGraphRead K f).comp (originalWholeUNormalizedMap K) =
      firstOriginalUFrameCommon_read K f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalWholeUNormalizedGraphRead K f (MvPolynomial.map (firstURawToChart K) (MvPolynomial.C a)) =
      firstOriginalUFrameCommon_read K f (MvPolynomial.C a)
    rw [MvPolynomial.map_C, originalWholeUNormalizedGraphRead_C]
    exact (show firstOriginalUFrameCommon_read K f (MvPolynomial.C a) = firstOriginalUCommon K a
      from MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change originalWholeUNormalizedGraphRead K f (MvPolynomial.map (firstURawToChart K) (MvPolynomial.X j)) =
      firstOriginalUFrameCommon_read K f (MvPolynomial.X j)
    rw [MvPolynomial.map_X, originalWholeUNormalizedGraphRead_X]
    exact (show firstOriginalUFrameCommon_read K f (MvPolynomial.X j) =
      exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip f) j)
      from MvPolynomial.eval₂Hom_X' _ _ _).symm

abbrev OriginalWholeUNormalizedCut (f : Fin 4 → Bool) := ActualGraphCut.Cut (originalWholeUNormalizedGraphRead K f)

def originalWholeURawNormalizedCutEquiv (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (firstOriginalUFrameCommon_read K f) ≃+* OriginalWholeUNormalizedCut K f :=
  ActualGraphCut.normalizedCutOfSurj_readEq
    (A := FirstOriginalReciprocalRawFour K) (B := OriginalWholeUNormalizedAmbient K) (S := OldVDenseU K)
    (originalWholeUNormalizedMap K) (originalWholeUNormalizedGraphRead K f) (firstOriginalUFrameCommon_read K f)
    (originalWholeUNormalizedMap_surjective K) (originalWholeUNormalizedGraphRead_comp K f)

theorem originalWholeURawNormalizedCutEquiv_mk (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalWholeURawNormalizedCutEquiv K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a) =
      ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f) (originalWholeUNormalizedMap K a) :=
  ActualGraphCut.normalizedCutOfSurj_readEq_mk
    (A := FirstOriginalReciprocalRawFour K) (B := OriginalWholeUNormalizedAmbient K) (S := OldVDenseU K)
    (originalWholeUNormalizedMap K) (originalWholeUNormalizedGraphRead K f) (firstOriginalUFrameCommon_read K f)
    (originalWholeUNormalizedMap_surjective K) (originalWholeUNormalizedGraphRead_comp K f) a

theorem originalWholeURawNormalizedCutEquiv_C (f : Fin 4 → Bool) (a : FirstUProduct K) :
    originalWholeURawNormalizedCutEquiv K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a)) =
      ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f) (MvPolynomial.C (firstURawToChart K a)) := by
  rw [originalWholeURawNormalizedCutEquiv_mk, originalWholeUNormalizedMap, MvPolynomial.map_C]

theorem originalWholeURawNormalizedCutEquiv_X (f : Fin 4 → Bool) (j : Fin 4) :
    originalWholeURawNormalizedCutEquiv K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j)) =
      ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f) (MvPolynomial.X j) := by
  rw [originalWholeURawNormalizedCutEquiv_mk, originalWholeUNormalizedMap, MvPolynomial.map_X]

#print axioms originalWholeUNormalizedGraphRead_comp
#print axioms originalWholeURawNormalizedCutEquiv_mk
#print axioms originalWholeURawNormalizedCutEquiv_C
#print axioms originalWholeURawNormalizedCutEquiv_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

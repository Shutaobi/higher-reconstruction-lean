import HROriginalKMPrincipalPairGeneration
import HROriginalKMSixChartSurfaceRingDiagram
import D5GeoKMUniversalSixthActualFivePivotIntersections

/-! For a named sixth–pivot overlap, the sixth side alone localizes at
its original V. The opposite named pivot contains the original U and
reads it as V's inverse. This is the *actual* native pair diagram over
the original contraction surface, in either order. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixMixedGeneration

open W4Universal UniversalResidual HROriginalKMSixChartSurfaceRingDiagram HROriginalPrincipalPairGeneration
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev namedSixthAndPivotV : OldUPrincipal K := oldUBaseToPu K (oldUV K)

private abbrev namedSixMixLeft : OldUPrincipal K →+* OldVDenseU K :=
  (exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K)

private abbrev namedSixMixRight (r : Fin 5) : EAt K r →+* OldVDenseU K :=
  (sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)

private abbrev namedSixMixPivotU (r : Fin 5) : EAt K r :=
  eAtCoeff K r (MvPolynomial.X none)

omit [CharZero K] in
private theorem namedSixMixLeft_reads_V :
    namedSixMixLeft K (namedSixthAndPivotV K) = exactOldVDenseU_V K := by
  change exactSixthVToOldVDenseU K (universalSixthBaseRead K (oldUV K)) = exactOldVDenseU_V K
  rw [exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU_V]

private theorem namedSixMixRight_reads_U (r : Fin 5) :
    namedSixMixRight K r (namedSixMixPivotU K r) = exactOldVDenseU_U K := by
  let e := exactReciprocalSixthCommonEquiv K
  let x := namedSixMixRight K r (namedSixMixPivotU K r)
  have h : e.symm x = universalSixthVReciprocal K :=
    (sixthPivotToSixthCommonEquiv_marked K r (MvPolynomial.X none)).trans (universalOldVCartanToSixth_U K)
  have he : x = e (universalSixthVReciprocal K) := (e.apply_symm_apply x).symm.trans (congrArg e h)
  exact he.trans (exactSixthVToOldVDenseU_reciprocal K)

theorem originalSixMixedPairProducts (r : Fin 5) :
    PairProducts (originalSixPairFstRing K none (some r)).hom (originalSixPairSndRing K none (some r)).hom := by
  change PairProducts (namedSixMixLeft K) (namedSixMixRight K r)
  have h : namedSixMixLeft K (namedSixthAndPivotV K) * namedSixMixRight K r (namedSixMixPivotU K r) = 1 := by
    rw [namedSixMixLeft_reads_V, namedSixMixRight_reads_U]
    exact (mul_comm _ _).trans (exactOldVDenseU_UV K)
  exact pairProducts_of_localization (namedSixMixLeft K) (namedSixMixRight K r)
    (namedSixthAndPivotV K) (exactReciprocalSixthCommonEquiv K) (fun _ => rfl) (namedSixMixPivotU K r) h

theorem originalSixMixedPairProducts_reverse (r : Fin 5) :
    PairProducts (originalSixPairFstRing K (some r) none).hom (originalSixPairSndRing K (some r) none).hom := by
  change PairProducts (namedSixMixRight K r) (namedSixMixLeft K)
  exact pairProducts_swap (namedSixMixLeft K) (namedSixMixRight K r) (originalSixMixedPairProducts K r)

#print axioms originalSixMixedPairProducts
#print axioms originalSixMixedPairProducts_reverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixMixedGeneration

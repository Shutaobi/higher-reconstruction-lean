import HROriginalKMSecondVAtlasPairs
import D5GeoKMUniversalSixthActualFivePivotIntersections

/-!
The actual normalized v/sixth common ring OldVDenseU maps to each
pair's native intersection. Its two restrictions to the actual pivots
are exactly the verified localizations used by the original sixth
chart. This constructs the missing common arrow, not a pointwise
comparison or an arbitrary choice of pair transport.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondSixthBandDense

open W4Universal UniversalResidual UniversalSixth
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualSixthPivotDenseRead (i : Fin 5) (a : EAt K i) :
    sixthPivotToOldCommonEquiv K i (sixthPivotDoubleRead K i a) =
      exactOldVDenseURead K (residualDenseSigma K i a) := by
  change sixthPivotToOldCommonEquiv K i
    (sixthPivotFromDenseRead K i (residualOpen K i a)) = _
  rw [sixthPivotToOldCommonEquiv_read]
  change exactOldVDenseURead K (residualDenseToOld K i (residualOpen K i a)) = _
  rw [residualDenseToOld_read]

def oldCommonBandRead (i j : Fin 5) : SwitchedPivot K i (slotBand i j) →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (localizedResidualSigma K i (slotBand i j))

def oldCommonToBand (i j : Fin 5) : Spec (.of (OldVDenseU K)) ⟶ vAtlasPair K i j :=
  Spec.map (CommRingCat.ofHom (oldCommonBandRead K i j))

theorem oldCommonBand_factors_pivot (i j : Fin 5) :
    (oldCommonBandRead K i j).comp (openSwitchedPivot K i (slotBand i j)) =
      (sixthPivotToOldCommonEquiv K i).toRingHom.comp (sixthPivotDoubleRead K i) := by
  apply RingHom.ext
  intro a
  change exactOldVDenseURead K
    (localizedResidualSigma K i (slotBand i j) (openSwitchedPivot K i (slotBand i j) a)) =
      sixthPivotToOldCommonEquiv K i (sixthPivotDoubleRead K i a)
  rw [localizedResidualSigma_read, actualSixthPivotDenseRead]

theorem oldCommonBand_transition (i j : Fin 5) :
    (oldCommonBandRead K i j).comp (vAtlasTRing K i j) = oldCommonBandRead K j i := by
  apply RingHom.ext
  intro a
  change exactOldVDenseURead K (localizedResidualSigma K i (slotBand i j) (vAtlasTRing K i j a)) =
    exactOldVDenseURead K (localizedResidualSigma K j (slotBand j i) a)
  rw [vAtlasTRing_dense]

theorem oldCommonToBand_reads_pivot (i j : Fin 5) :
    oldCommonToBand K i j ≫ vAtlasF K i j =
      Spec.map (CommRingCat.ofHom
        ((sixthPivotToOldCommonEquiv K i).toRingHom.comp (sixthPivotDoubleRead K i))) := by
  simp only [oldCommonToBand, vAtlasF, pivotOpen, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    oldCommonBand_factors_pivot]

theorem oldCommonToBand_reads_transition (i j : Fin 5) :
    oldCommonToBand K i j ≫ vAtlasT K i j = oldCommonToBand K j i := by
  simp only [oldCommonToBand, vAtlasT, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    oldCommonBand_transition]

#print axioms actualSixthPivotDenseRead
#print axioms oldCommonBand_factors_pivot
#print axioms oldCommonBand_transition
#print axioms oldCommonToBand_reads_pivot
#print axioms oldCommonToBand_reads_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondSixthBandDense

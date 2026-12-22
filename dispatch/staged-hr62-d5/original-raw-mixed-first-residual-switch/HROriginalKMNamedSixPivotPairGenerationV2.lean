import HROriginalKMPrincipalPairGeneration
import HROriginalKMSixChartSurfaceRingDiagram
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! For two named pivots the original band is exactly the set of
changed projective slots. The whole product in the opposite pivot
really is the inverse of the left pivot's principal mark in the
actual overlap ring. No extra denominator or first inversion enters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixPivotGeneration

open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalKMSixChartSurfaceRingDiagram HROriginalPrincipalPairGeneration
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem namedPivotFrame_denseRatio (r : Fin 5) (s : Fin 4) :
    actualOriginalVFrameVar K (actualOriginalVFrameOfPivot r) s = originalDenseRatioAt K r s := by
  by_cases hs : s.castSucc < r
  · simp [actualOriginalVFrameVar, actualOriginalVFrameOfPivot, originalDenseRatioAt, hs]
  · simp [actualOriginalVFrameVar, actualOriginalVFrameOfPivot, originalDenseRatioAt, hs]

private theorem namedPivotBand_denseRatio_inverse (i j : Fin 5) (s : Fin 4) (hs : s ∈ slotBand i j) :
    originalDenseRatioAt K i s * originalDenseRatioAt K j s = 1 := by
  have h : s ∈ originalVFrameDiff (actualOriginalVFrameOfPivot i) (actualOriginalVFrameOfPivot j) := by
    apply (originalVFrameDiff_mem _ _ _).mpr
    rcases (slotBand_iff i j s).mp hs with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · simp [actualOriginalVFrameOfPivot, hi, hj]
    · simp [actualOriginalVFrameOfPivot, hi, hj]
  have h' := originalVArbitraryFrame_flip K (actualOriginalVFrameOfPivot i) (actualOriginalVFrameOfPivot j) s h
  simpa only [namedPivotFrame_denseRatio] using h'

private theorem namedPivotDen_dense (r : Fin 5) (J : Finset (Fin 4)) :
    residualDenseSigma K r (pivotSwitchDenominator K r J) = ∏ s ∈ J, originalDenseRatioAt K r s := by
  simp only [pivotSwitchDenominator, switchDenominator, map_prod, ambientResidualRead_X, residualDenseSigma_oldRatio]

private theorem namedPivotPair_dense_inverse (i j : Fin 5) :
    residualDenseSigma K i (pivotSwitchDenominator K i (slotBand i j)) *
      residualDenseSigma K j (pivotSwitchDenominator K j (slotBand j i)) = 1 := by
  rw [namedPivotDen_dense, namedPivotDen_dense, slotBand_symm j i, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _s ∈ slotBand i j, (1 : OldVDense K) :=
      Finset.prod_congr rfl (fun s hs => namedPivotBand_denseRatio_inverse K i j s hs)
    _ = 1 := Finset.prod_const_one

theorem originalNamedPivotPair_bandInverse (i j : Fin 5) :
    openSwitchedPivot K i (slotBand i j) (pivotSwitchDenominator K i (slotBand i j)) *
      vAtlasTRing K i j (openSwitchedPivot K j (slotBand j i) (pivotSwitchDenominator K j (slotBand j i))) = 1 := by
  apply localizedResidualSigma_injective K i (slotBand i j)
  rw [map_mul, map_one, vAtlasTRing_dense, localizedResidualSigma_read, localizedResidualSigma_read]
  exact namedPivotPair_dense_inverse K i j

theorem originalSixPivotPairProducts (i j : Fin 5) :
    PairProducts (originalSixPairFstRing K (some i) (some j)).hom (originalSixPairSndRing K (some i) (some j)).hom := by
  let L := slotBand i j
  let l := openSwitchedPivot K i L
  let r := (vAtlasTRing K i j).comp (openSwitchedPivot K j (slotBand j i))
  change PairProducts l r
  exact pairProducts_of_localization l r (pivotSwitchDenominator K i L)
    (RingEquiv.refl (SwitchedPivot K i L)) (fun _ => rfl) (pivotSwitchDenominator K j (slotBand j i))
    (originalNamedPivotPair_bandInverse K i j)

#print axioms originalNamedPivotPair_bandInverse
#print axioms originalSixPivotPairProducts

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixPivotGeneration

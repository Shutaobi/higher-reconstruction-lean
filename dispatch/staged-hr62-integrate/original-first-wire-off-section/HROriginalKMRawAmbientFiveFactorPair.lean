import HROriginalKMRawAmbientFiveFlip
import HROriginalKMMarkedP1FactorRead

/-! Both actual original ambient legs, read in each genuine relative P¹,
are the same morphism. This uses the original reciprocal switches; a
factor differs only when the corresponding original frame mark differs. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientExactSwitch HROriginalRawAmbientFiveFlip
universe u
variable (K : Type u) [Field K]
local instance rawFactorWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawFactorFirst : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance rawFactorSame (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance rawFactorMixed (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

def rawChartToLine (a : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    rawAmbientAffineSpec K ⟶ markedP1 (HROriginalWireBase.Raw K) :=
  lineTestChart (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) ≫
    lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)

theorem rawChartToLine_over_base (a : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    rawChartToLine K a j ≫ lineToBase (HROriginalWireBase.Raw K) =
      originalRawAmbientChartToPolynomial K := by
  rw [rawChartToLine, Category.assoc, lineInclude_toBase, lineTestChart_toBase]
  rfl

theorem rawChartToLine_samePair (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hFirst : a.firstV = b.firstV) (hJ : originalVFrameDiff b.residual a.residual ⊆ J) (j : Option (Fin 4)) :
    rawAmbientExactIncl K J false ≫ rawChartToLine K a j =
      rawAmbientExactSwitch K a b J false ≫ rawAmbientExactIncl K J false ≫ rawChartToLine K b j := by
  let O := openRead (FirstUProduct K) J
  let T := partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual)
  change exactSpecMap O ≫ rawChartToLine K a j = exactSpecMap T ≫ exactSpecMap O ≫ rawChartToLine K b j
  simp only [rawChartToLine, lineTestFactor_natural]
  change lineTestChart (originalRawResidualBaseRead K J) (rawSameSlot K J j) ≫
      lineInclude (HROriginalWireBase.Raw K) (frameMarks a j) =
    lineTestChart (T.comp (originalRawResidualBaseRead K J)) (T (rawSameSlot K J j)) ≫
      lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)
  rw [originalRawResidualBaseRead_fixed]
  apply lineTestChart_agrees
  · intro h
    cases j with
    | none => exact (rawSameSlot_first_fixed K J (originalVFrameDiff b.residual a.residual)).symm
    | some j =>
      have hn : j ∉ originalVFrameDiff b.residual a.residual :=
        fun hm => (originalVFrameDiff_mem b.residual a.residual j).mp hm h.symm
      exact (rawSameSlot_residual_fixed K J (originalVFrameDiff b.residual a.residual) j hn).symm
  · intro h
    cases j with
    | none => exact (h hFirst).elim
    | some j =>
      have hm := (originalVFrameDiff_mem b.residual a.residual j).mpr (fun he => h he.symm)
      exact rawSameSlot_residual_inverse K J (originalVFrameDiff b.residual a.residual) j hm (hJ hm)

private theorem rawMixedAmbientIncl_eq (J : Finset (Fin 4)) :
    rawAmbientExactIncl K J true =
      exactSpecMap ((actualRawResidualToFirstRatio K J).comp (openRead (FirstUProduct K) J)) := by
  change rawAmbientMixedToResidual K J ≫ rawAmbientResidualFst K J = _
  simp only [rawAmbientMixedToResidual, rawAmbientResidualFst, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem rawChartToLine_mixedPair (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hJ : originalVFrameDiff b.residual a.residual ⊆ J) (j : Option (Fin 4)) :
    rawAmbientExactIncl K J true ≫ rawChartToLine K a j =
      rawAmbientExactSwitch K a b J true ≫ rawAmbientExactIncl K J true ≫ rawChartToLine K b j := by
  let T := actualRawProjectiveFrameTransition K b a J
  rw [rawMixedAmbientIncl_eq]
  change exactSpecMap _ ≫ rawChartToLine K a j = exactSpecMap T ≫ exactSpecMap _ ≫ rawChartToLine K b j
  simp only [rawChartToLine, lineTestFactor_natural]
  change lineTestChart (originalRawMixedBaseRead K J) (rawMixedSlot K J j) ≫
      lineInclude (HROriginalWireBase.Raw K) (frameMarks a j) =
    lineTestChart (T.comp (originalRawMixedBaseRead K J)) (T (rawMixedSlot K J j)) ≫
      lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)
  rw [originalRawMixedBaseRead_fixed]
  apply lineTestChart_agrees
  · intro h
    cases j with
    | none => exact (rawMixedSlot_first_fixed K b a J h.symm).symm
    | some j => exact (rawMixedSlot_residual_fixed K b a J j h.symm).symm
  · intro h
    cases j with
    | none => exact rawMixedSlot_first_inverse K b a J (fun he => h he.symm)
    | some j =>
      have hn : b.residual j ≠ a.residual j := fun he => h he.symm
      exact rawMixedSlot_residual_inverse K b a J j hn (hJ ((originalVFrameDiff_mem b.residual a.residual j).mpr hn))

theorem rawChartToLine_exactPair (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (e : Bool)
    (hFirst : e = false → a.firstV = b.firstV)
    (hJ : originalVFrameDiff b.residual a.residual ⊆ J) (j : Option (Fin 4)) :
    rawAmbientExactIncl K J e ≫ rawChartToLine K a j =
      rawAmbientExactSwitch K a b J e ≫ rawAmbientExactIncl K J e ≫ rawChartToLine K b j := by
  cases e
  · exact rawChartToLine_samePair K a b J (hFirst rfl) hJ j
  · exact rawChartToLine_mixedPair K a b J hJ j

#print axioms rawChartToLine_over_base
#print axioms rawChartToLine_samePair
#print axioms rawChartToLine_mixedPair
#print axioms rawChartToLine_exactPair

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

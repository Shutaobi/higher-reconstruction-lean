import D5ActualKMPrintedOldRawFrameSpecComparison
import HROriginalKMRawAmbientFiveFactorGlobal

/-! The actual old scheme, not a new gluing, has the 32 printed
kernel quotients as its full ambient inverse images. On each of
these charts its five marked projective maps are the original
ones. No properness or Karmazyn bundle is inferred here. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawAmbientGlue
open HROriginalRawAmbientFiveFactor
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMPrintedOldRawFrameIncl (a : OriginalPublishedFrameIndex) :
    originalKMPrintedOldRawFrameSpec K a ⟶ independentOldRawScheme K :=
  (originalKMPrintedOldRawFrameSchemeIso K a).inv ≫ independentOldRawChartIncl K a

theorem originalKMPrintedOldRawFrame_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (originalKMPrintedOldRawFrameIncl K a)
      (originalKMPrintedOldRawFrameIntoAmbient K a)
      (independentOldRawInAmbient K) (literalOriginalRawAmbientIncl K (independentOldRawFrame a)) := by
  let e := originalKMPrintedOldRawFrameSchemeIso K a
  refine (independentOldRawChart_cartesian K a).of_iso e
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change independentOldRawChartIncl K a ≫ 𝟙 _ =
      e.hom ≫ (e.inv ≫ independentOldRawChartIncl K a)
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · change originalRawFrameClosureInclusion K a.1 a.2 ≫ 𝟙 _ =
      e.hom ≫ originalKMPrintedOldRawFrameIntoAmbient K a
    rw [Category.comp_id]
    exact (originalKMPrintedOldRawFrameSchemeIso_ambient K a).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem originalKMPrintedOldRawFrame_reads_line (a : OriginalPublishedFrameIndex)
    (j : Option (Fin 4)) :
    (originalKMPrintedOldRawFrameIncl K a ≫ independentOldRawInAmbient K) ≫ rawAmbientToLine K j =
      originalKMPrintedOldRawFrameIntoAmbient K a ≫ rawChartToLine K (independentOldRawFrame a) j := by
  rw [(originalKMPrintedOldRawFrame_cartesian K a).w, Category.assoc, rawAmbientToLine_on_chart]

#print axioms originalKMPrintedOldRawFrameIncl
#print axioms originalKMPrintedOldRawFrame_cartesian
#print axioms originalKMPrintedOldRawFrame_reads_line
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

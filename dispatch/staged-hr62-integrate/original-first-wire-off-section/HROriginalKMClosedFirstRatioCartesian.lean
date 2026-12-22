import HROriginalKMClosedFirstRatioWholeRanges

/-! The six canonical fifth-component restrictions are genuine Scheme
pullbacks of the five labelled P¹ components' original affine cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedFirstRatioWhole_sixth_cartesian :
    IsPullback (lineInclude K false) (closedFirstRatioComponentLeft K c i hi)
      (closedFirstRatioComponentToActualFibre K c i hi)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) none) := by
  letI := lineInclude_isOpen K false
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) none
  exact openCartesian_of_range _ _ (closedFirstRatioComponentToActualFibre_left K c i hi)
    (closedFirstRatioWhole_sixth_inverseRange K c i hi)

theorem closedFirstRatioWhole_VTwo_cartesian :
    IsPullback (lineInclude K true) (closedFirstRatioComponentRight K c i hi)
      (closedFirstRatioComponentToActualFibre K c i hi)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)) := by
  letI := lineInclude_isOpen K true
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some 2)
  exact openCartesian_of_range _ _ (closedFirstRatioComponentToActualFibre_right K c i hi)
    (closedFirstRatioWhole_VTwo_inverseRange K c i hi)

theorem closedFirstRatioWhole_VThree_cartesian :
    IsPullback (lineInclude K true) (closedFirstRatioVThreeMap K c i hi)
      (closedFirstRatioComponentToActualFibre K c i hi)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)) := by
  letI := lineInclude_isOpen K true
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some 3)
  exact openCartesian_of_range _ _ (closedFirstRatioComponentToActualFibre_VThree K c i hi)
    (closedFirstRatioWhole_VThree_inverseRange K c i hi)

theorem closedFirstRatioWhole_torus_cartesian (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    IsPullback (closedFirstRatioTorusIncl K) (closedFirstRatioTorusMap K c i hi r)
      (closedFirstRatioComponentToActualFibre K c i hi)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) := by
  letI := lineInclude_isOpen K false
  letI : IsOpenImmersion (closedFirstRatioTorusIncl K) := by unfold closedFirstRatioTorusIncl; infer_instance
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some r)
  exact openCartesian_of_range _ _ (closedFirstRatioTorusInflate K c i hi r)
    (closedFirstRatioWhole_torus_inverseRange K c i hi r hr)

#print axioms closedFirstRatioWhole_sixth_cartesian
#print axioms closedFirstRatioWhole_VTwo_cartesian
#print axioms closedFirstRatioWhole_VThree_cartesian
#print axioms closedFirstRatioWhole_torus_cartesian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent

import HROriginalKMClosedNormalizationFieldCover
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Test every actual chart point using its own prime residue field,
then use the verified field-valued component factorization. This proves
global underlying coverage of the same closed κ scheme by the five
actual components, without assuming a point is K-rational. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalChartFieldFibre
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedPointCoverRing (a : Option (Fin 5)) : CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)

variable (a : Option (Fin 5))

abbrev ActualKappaChartResidueField (x : PrimeSpectrum (originalSixFieldWhole K c i hi (residue c) a)) : Type u :=
  x.asIdeal.ResidueField

abbrev actualKappaChartResidueRead (x : PrimeSpectrum (originalSixFieldWhole K c i hi (residue c) a)) :
    originalSixFieldWhole K c i hi (residue c) a →+* ActualKappaChartResidueField K c i hi a x :=
  algebraMap (originalSixFieldWhole K c i hi (residue c) a) (ActualKappaChartResidueField K c i hi a x)

theorem actualKappaChartResidue_hits (x : PrimeSpectrum (originalSixFieldWhole K c i hi (residue c) a))
    (y : PrimeSpectrum (ActualKappaChartResidueField K c i hi a x)) :
    (exactSpecMap (actualKappaChartResidueRead K c i hi a x)).base y = x := by
  have hy : y.asIdeal = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right y.isPrime.ne_top
  apply PrimeSpectrum.ext
  change Ideal.comap (actualKappaChartResidueRead K c i hi a x) y.asIdeal = x.asIdeal
  rw [hy, ← RingHom.ker_eq_comap_bot]
  exact Ideal.ker_algebraMap_residueField x.asIdeal

theorem actualPublishedCompletedKappa_markedComponents_cover
    (x : publishedCompletedFieldFibre K c i hi (residue c)) :
    ∃ (j : Fin 5) (y : markedP1 K), (closedVActualComponent K c i hi j).base y = x := by
  obtain ⟨a, z, hz⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) x
  let w : PrimeSpectrum (ActualKappaChartResidueField K c i hi a z) := ⟨⊥, Ideal.bot_prime⟩
  obtain ⟨j, t, ht⟩ := publishedClosedFibreFieldReadsThroughMarkedComponent K c i hi a
    (actualKappaChartResidueRead K c i hi a z)
  refine ⟨j, t.base w, ?_⟩
  rw [← Scheme.comp_base_apply, ht, Scheme.comp_base_apply, actualKappaChartResidue_hits, hz]

#print axioms actualKappaChartResidue_hits
#print axioms actualPublishedCompletedKappa_markedComponents_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end

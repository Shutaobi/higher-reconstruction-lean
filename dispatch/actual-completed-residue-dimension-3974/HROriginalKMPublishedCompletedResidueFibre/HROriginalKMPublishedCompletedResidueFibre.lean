import HROriginalKMPublishedCompletedNamedFibreCover
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The field-fibre construction specializes to the actual residue field
of every prime of the original completed target. Its base map lands at
that prime, not a chosen K-rational approximation or only the closed origin. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMPrincipalRingScheme HROriginalPublishedIndependentCompleted
universe u
variable {K : Type u} [Field K] (c : K)

abbrev OriginalCompletedResidueField (x : PrimeSpectrum (Local.BaseRing c)) : Type u :=
  x.asIdeal.ResidueField

abbrev originalCompletedResidueRead (x : PrimeSpectrum (Local.BaseRing c)) :
    Local.BaseRing c →+* OriginalCompletedResidueField c x :=
  algebraMap (Local.BaseRing c) (OriginalCompletedResidueField c x)

theorem originalCompletedResidueRead_ker (x : PrimeSpectrum (Local.BaseRing c)) :
    RingHom.ker (originalCompletedResidueRead c x) = x.asIdeal :=
  Ideal.ker_algebraMap_residueField x.asIdeal

theorem originalCompletedResidueTest_hits (x : PrimeSpectrum (Local.BaseRing c))
    (y : PrimeSpectrum (OriginalCompletedResidueField c x)) :
    (exactSpecMap (originalCompletedResidueRead c x)).base y = x := by
  have hy : y.asIdeal = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right y.isPrime.ne_top
  apply PrimeSpectrum.ext
  change Ideal.comap (originalCompletedResidueRead c x) y.asIdeal = x.asIdeal
  rw [hy, ← RingHom.ker_eq_comap_bot]
  exact originalCompletedResidueRead_ker c x

variable (K) [CharZero K] (i : K) (hi : i ^ 2 = -1)
variable (x : PrimeSpectrum (Local.BaseRing c))

abbrev publishedCompletedResidueFibre : Scheme.{u} :=
  publishedCompletedFieldFibre K c i hi (originalCompletedResidueRead c x)

theorem publishedCompletedResidueFibre_isPullback :
    IsPullback (publishedCompletedFieldFibre_toGraph K c i hi (originalCompletedResidueRead c x))
      (publishedCompletedFieldFibre_toField K c i hi (originalCompletedResidueRead c x))
      (publishedIndependentCompletedContraction K c i hi) (exactSpecMap (originalCompletedResidueRead c x)) :=
  publishedCompletedFieldFibre_isPullback K c i hi (originalCompletedResidueRead c x)

#print axioms originalCompletedResidueRead_ker
#print axioms originalCompletedResidueTest_hits
#print axioms publishedCompletedResidueFibre_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre

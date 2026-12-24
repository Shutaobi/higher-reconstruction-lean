import HROriginalKMClosedNormalizationFieldCover
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Upgrade the exact five-component field test on the six genuine
affine fibre charts to every scheme point of the original residue
fibre. We use the fraction field of the quotient by the actual prime,
not a selected replacement normalization. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedFibreChartCoverRing81 (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfaceWhole K a) i hi (residue c)

private theorem primePointFactorThroughFraction81 {A : Type u} [CommRing A]
    (y : PrimeSpectrum A) :
    let F := FractionRing (A ⧸ y.asIdeal)
    let m : A →+* F := (algebraMap (A ⧸ y.asIdeal) F).comp (Ideal.Quotient.mk y.asIdeal)
    (exactSpecMap m).base (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum F) = y := by
  intro F m
  apply PrimeSpectrum.ext
  ext v
  change m v ∈ (⊥ : Ideal F) ↔ v ∈ y.asIdeal
  rw [Ideal.mem_bot]
  change algebraMap (A ⧸ y.asIdeal) F (Ideal.Quotient.mk y.asIdeal v) = 0 ↔ v ∈ y.asIdeal
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective (A ⧸ y.asIdeal) F) (h.trans (map_zero _).symm))
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]

theorem originalFiveD5ComponentsCoverActualClosedFibre81
    (x : publishedCompletedFieldFibre K c i hi (residue c)) :
    ∃ (j : Fin 5) (z : markedP1 K), (closedVActualComponent K c i hi j).base z = x := by
  obtain ⟨a,y,hy⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) x
  let A := originalSixFieldWhole K c i hi (residue c) a
  let p : PrimeSpectrum A := y
  let F := FractionRing (A ⧸ p.asIdeal)
  let m : A →+* F := (algebraMap (A ⧸ p.asIdeal) F).comp (Ideal.Quotient.mk p.asIdeal)
  let q : PrimeSpectrum F := ⟨⊥, Ideal.bot_prime⟩
  have hp : (exactSpecMap m).base q = p :=
    primePointFactorThroughFraction81 p
  obtain ⟨j,t,ht⟩ := publishedClosedFibreFieldReadsThroughMarkedComponent K c i hi a m
  refine ⟨j,t.base q,?_⟩
  have he := congrArg (fun g : Spec (CommRingCat.of F) ⟶
    publishedCompletedFieldFibre K c i hi (residue c) => g.base q) ht
  simp only [Scheme.comp_base_apply] at he
  rw [hp] at he
  exact he.trans hy

#print axioms originalFiveD5ComponentsCoverActualClosedFibre81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end

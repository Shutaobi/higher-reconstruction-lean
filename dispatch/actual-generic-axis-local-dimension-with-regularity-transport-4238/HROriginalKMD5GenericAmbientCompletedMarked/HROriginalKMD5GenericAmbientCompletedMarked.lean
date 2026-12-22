import HROriginalKMD5GenericAmbientRegularDimension
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Selected-coordinate form of Stacks Project [07NY], [0C0S](2).
The coefficient field and all three original generators are prescribed.
Completing a regular Noetherian local ring preserves regularity and its
dimension. The completed images of a minimal system generate the
maximal ideal and give the indicated power-series isomorphism (the
map used in the proof of [0C0S], not just an abstract Cohen ring). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalSectionLocalization
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def RegularLocalThreeCompletion_07NY_0C0S : Prop :=
  ∀ (F R : Type u) [Field F] [CommRing R] [IsLocalRing R]
    (s : F →+* R) (r : R →+* F)
    (p : Chart.Axis → R),
    r.comp s = RingHom.id F →
    RingHom.ker r = IsLocalRing.maximalIdeal R →
    IsNoetherianRing R →
    KrullDimensionExactly R 3 →
    MinimalGeneratorCount (IsLocalRing.maximalIdeal R) 3 →
    Ideal.span (Set.range p) = IsLocalRing.maximalIdeal R →
    ∃ (e : Chart.Ring3 F ≃+* AdicCompletion (IsLocalRing.maximalIdeal R) R),
      (∀ k : F, e (MvPowerSeries.C k) = algebraMap R _ (s k)) ∧
      (∀ j : Chart.Axis, e (MvPowerSeries.X j) = algebraMap R _ (p j))

variable {K : Type u} [Field K] (c : K)

abbrev OriginalD5AmbientGenericCompleted :=
  AdicCompletion (IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c))
    (OriginalD5AmbientGenericLocal c)

/-- The two specified reads concern the literal original local ring at
its axis prime, not a formal summand of the polynomial generic fibre. -/
theorem originalD5AmbientGenericCompletedMarkedEquiv
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u}) :
    ∃ (e : Chart.Ring3 (Generic K) ≃+* OriginalD5AmbientGenericCompleted c),
      (∀ k : Generic K, e (MvPowerSeries.C k) = algebraMap
        (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericCoeff c k)) ∧
      (∀ j : Chart.Axis, e (MvPowerSeries.X j) = algebraMap
        (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericParameters c j)) := by
  let P := RingHom.ker (originalD5AmbientAxisRead c)
  letI : P.IsPrime := RingHom.ker_isPrime (originalD5AmbientAxisRead c)
  obtain ⟨hN, hDim, hMin⟩ := originalD5AmbientGenericLocal_regular_dimension c disk
  exact completedRegular (Generic K) (OriginalD5AmbientGenericLocal c)
    (originalD5AmbientGenericCoeff c) (sectionRead (originalD5AmbientAxisRead c))
    (originalD5AmbientGenericParameters c)
    (sectionRead_sectionCoeff _ _ (Section.on_axis c))
    (sectionRead_ker _ _ (Section.on_axis c))
    hN hDim hMin (originalD5AmbientGenericParameters_span_maximal c)

#print axioms originalD5AmbientGenericCompletedMarkedEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry

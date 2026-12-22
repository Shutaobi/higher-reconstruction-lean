import HigherReconstruction.DiagonalSection31CFOriginalA8NativeInteriorPullbackForm31
import HigherReconstruction.DiagonalSection31CFOrderedA8OpenRead31
import HigherReconstruction.DiagonalSection31CFOriginalA8SignedSumCornerLifts31
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The global *coordinate* integral of the original ordered wedge equals
the one actually partitioned on the Windows PC. The signed output uses
the existing finite Borel sum; no assumption about integration on an
arbitrary compact manifold is made here. Normalization is once per
edge and uses the existing ordered product Lebesgue measure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped BigOperators Classical

variable {b n : ℕ}

theorem cf31OriginalA8_orderedTopIntegralOfNativePhase31
    (G : Graph b n) (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ (e : Slot b n) (x : OpenChart ℝ b n),
      Θ e x.val = cf31PrintedEdgePhase G x.val e) :
    (∫ y in cf31OrderedOpenDomain b n,
       cf31OriginalA8CompactPhaseCoefficient31 Θ (fun e => fderiv ℝ (Θ e))
         ((cf31OrderedChartRead b n).symm y)
       ∂(RealGround.groundProduct (2*b+n))) =
      (actualRealAnalytic31.volumes b n).weight G := by
  calc
    _ = ∫ y in cf31OrderedOpenDomain b n, (cf31OrderedA8Matrix G y).det
          ∂(RealGround.groundProduct (2*b+n)) := by
      apply setIntegral_congr_fun (cf31OrderedOpenDomain_measurable b n)
      intro y hy
      let z : Chart ℝ b n := (cf31OrderedChartRead b n).symm y
      have hz : z ∈ actualRealChartDomain31 b n := hy
      let x : OpenChart ℝ b n := ⟨z, hz⟩
      have hread := (cf31OriginalA8_nativePullbackCoefficient31 G Θ hΘ x).trans
        (cf31OrderedA8Matrix_det G x.val).symm
      change cf31OriginalA8CompactPhaseCoefficient31 Θ (fun e => fderiv ℝ (Θ e)) z =
        (cf31OrderedA8Matrix G (cf31OrderedChartRead b n z)).det at hread
      have hzinv : cf31OrderedChartRead b n z = y :=
        (cf31OrderedChartRead b n).apply_symm_apply y
      rw [hzinv] at hread
      exact hread
    _ = ∫ x : OpenChart ℝ b n, printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x
          ∂(actualRealChartVolume31 b n) := cf31OrderedA8_integral_eq_open G
    _ = _ := (actualRealAnalytic_printedA8Weight31 G).symm

theorem cf31OriginalA8_orderedTopIntegralOverCornerLifts31
    {ι : Type*} [Fintype ι]
    (G : Graph b n) (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ (e : Slot b n) (x : OpenChart ℝ b n),
      Θ e x.val = cf31PrintedEdgePhase G x.val e)
    (C : ι → Finset (Slot b n)) (s K : ι → Set (Chart ℝ b n))
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : ι → Chart ℝ b n → ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (hK : ∀ i, IsCompact (K i))
    (hsK : ∀ i, s i ⊆ K i) (hstrict : ∀ i, s i ⊆ cf31A8CornerStrict (C i))
    (hf : ∀ i, Set.InjOn (f i) (s i))
    (hd : ∀ i y, y ∈ s i → HasFDerivWithinAt (f i) (F i y) (s i) y)
    (hread : ∀ i y, y ∈ s i → a i y =
      cf31NormalizedA8WedgeEval G (f i y) (fun q => F i y (Pi.single q 1)))
    (hL : ∀ i, IntegrableOn (a i) (s i) (actualRealSlotVolume31 b n))
    (hcover : (⋃ i, f i '' s i) = actualRealChartDomain31 b n)
    (hdisj : Pairwise (fun i j => Disjoint (f i '' s i) (f j '' s j))) :
    (∫ y in cf31OrderedOpenDomain b n,
       cf31OriginalA8CompactPhaseCoefficient31 Θ (fun e => fderiv ℝ (Θ e))
         ((cf31OrderedChartRead b n).symm y)
       ∂(RealGround.groundProduct (2*b+n))) =
      ∑ i, ∫ y in cf31A8CornerLiftCell31 (C i) (s i),
        cf31A8OrientedCoefficient (F i) (a i) y ∂(actualRealSlotVolume31 b n) := by
  exact (cf31OriginalA8_orderedTopIntegralOfNativePhase31 G Θ hΘ).trans
    (cf31ActualA8_signedSumOverCornerLifts31 G C s K f F a hs hK hsK hstrict hf hd hread hL hcover hdisj)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_orderedTopIntegralOfNativePhase31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_orderedTopIntegralOverCornerLifts31

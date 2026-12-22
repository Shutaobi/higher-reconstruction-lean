import D5GeoKMActualCompletedRawFiveFieldRead
import D5GeoKMActualOriginalFiveValuationReframe

/-! A field point in an actual completed original graph chart over a
valuative test base gives an integral point in one of the actual
five-coordinate ambient affine charts.  On the field the integral
evaluation is exactly the coordinate reframe of the given graph point.
Factoring this point through the closed graph is a separate step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalRawAmbientFiveFlip

universe u v w
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance valuationAmbientReadWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance valuationAmbientReadDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance valuationAmbientReadCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

variable {V : Type v} {F : Type w} [CommRing V] [Field F]

theorem actualCompletedOriginalValuationAmbientRead (a : OriginalPublishedFrameIndex)
    (g : originalCompletedFiveChartRing K c i hi a →+* F)
    (ι : V →+* F) (base : Local.BaseRing c →+* V)
    (hbase : ι.comp base = actualCompletedRawFiveFieldBase K c i hi a g)
    (valuation : ∀ x : F, x ≠ 0 → (∃ r : V, ι r = x) ∨ (∃ r : V, ι r = x⁻¹)) :
    ∃ b : OriginalPublishedFrameIndex, ∃ z : Option (Fin 4) → V,
      (∀ j, actualFiveValuationMark a j ≠ actualFiveValuationMark b j →
        actualCompletedRawFiveFieldSlot K c i hi a g j ≠ 0) ∧
      ι.comp (MvPolynomial.eval₂Hom base z) =
        MvPolynomial.eval₂Hom (actualCompletedRawFiveFieldBase K c i hi a g)
          (fun j => if actualFiveValuationMark a j = actualFiveValuationMark b j
            then actualCompletedRawFiveFieldSlot K c i hi a g j
            else (actualCompletedRawFiveFieldSlot K c i hi a g j)⁻¹) := by
  obtain ⟨b, z, hn, hz⟩ := actualOriginalFiveValuationReframe ι valuation a
    (actualCompletedRawFiveFieldSlot K c i hi a g)
  refine ⟨b, z, hn, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro t
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun hbase t
  · intro j
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    exact hz j

#print axioms actualCompletedOriginalValuationAmbientRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators

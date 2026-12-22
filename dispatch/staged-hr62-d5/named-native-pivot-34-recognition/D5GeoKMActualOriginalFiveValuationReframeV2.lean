import D5GeoKMActualOriginalFiveValuationFrame
import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! A genuine original frame can be changed over the field of a
valuation test. Only switched slots need to be units and their ratios
are exactly inverted. In particular the field point lies in the
principal common open of the actual five-coordinate polynomial chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HROriginalRawAmbientFiveFlip HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HigherReconstruction.D5Contact.HROriginalValuationPair
universe u v w
variable {V : Type u} {F : Type v} [CommRing V] [Field F]

def actualFiveValuationMark (a : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex) (j : Option (Fin 4)) : Bool :=
  frameMarks ⟨a.1, a.2⟩ j

private def valuationSeedX (b : Bool) (x : F) : F := if b then x else 1
private def valuationSeedY (b : Bool) (x : F) : F := if b then 1 else x

private theorem valuationSeed_read (ι : V →+* F) (b b' : Bool) (x : F) (r : V)
    (h : pairChartRead ι (valuationSeedX b x) (valuationSeedY b x) b' r) :
    (b ≠ b' → x ≠ 0) ∧ ι r = if b = b' then x else x⁻¹ := by
  cases b <;> cases b' <;>
    simpa [pairChartRead, valuationSeedX, valuationSeedY, one_div] using h

theorem actualOriginalFiveValuationReframe (ι : V →+* F)
    (valuation : ∀ x : F, x ≠ 0 → (∃ r : V, ι r = x) ∨ (∃ r : V, ι r = x⁻¹))
    (a : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex) (x : Option (Fin 4) → F) :
    ∃ b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex, ∃ z : Option (Fin 4) → V,
      (∀ j, actualFiveValuationMark a j ≠ actualFiveValuationMark b j → x j ≠ 0) ∧
      ∀ j, ι (z j) = if actualFiveValuationMark a j = actualFiveValuationMark b j then x j else (x j)⁻¹ := by
  let X := fun j => valuationSeedX (actualFiveValuationMark a j) (x j)
  let Y := fun j => valuationSeedY (actualFiveValuationMark a j) (x j)
  have h (j : Option (Fin 4)) : X j ≠ 0 ∨ Y j ≠ 0 := by
    cases ht : actualFiveValuationMark a j <;> simp [X, Y, valuationSeedX, valuationSeedY, ht]
  obtain ⟨b, z, hz⟩ := actualOriginalFiveValuationFrame ι valuation X Y h
  have h' (j : Option (Fin 4)) := valuationSeed_read ι
    (actualFiveValuationMark a j) (actualFiveValuationMark b j) (x j) (z j) (hz j)
  exact ⟨b, z, fun j => (h' j).1, fun j => (h' j).2⟩

variable (R : Type w) [CommRing R]

def actualFiveValuationFlipSlots (a b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex) : Finset (Option (Fin 4)) :=
  Finset.univ.filter (fun j => actualFiveValuationMark a j ≠ actualFiveValuationMark b j)

def actualFiveValuationDenominator (a b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex) : MvPolynomial (Option (Fin 4)) R :=
  ∏ j ∈ actualFiveValuationFlipSlots a b, MvPolynomial.X j

theorem actualFiveValuationDenominator_ne_zero (a b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex)
    (p : R →+* F) (x : Option (Fin 4) → F)
    (h : ∀ j, actualFiveValuationMark a j ≠ actualFiveValuationMark b j → x j ≠ 0) :
    MvPolynomial.eval₂Hom p x (actualFiveValuationDenominator R a b) ≠ 0 := by
  rw [actualFiveValuationDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [MvPolynomial.eval₂Hom_X']
  exact h j ((Finset.mem_filter.mp hj).2)

def actualFiveValuationOverlapPoint (a b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex)
    (p : R →+* F) (x : Option (Fin 4) → F)
    (h : ∀ j, actualFiveValuationMark a j ≠ actualFiveValuationMark b j → x j ≠ 0) :
    Localization.Away (actualFiveValuationDenominator R a b) →+* F :=
  IsLocalization.Away.lift (g := MvPolynomial.eval₂Hom p x) (actualFiveValuationDenominator R a b)
    (isUnit_iff_ne_zero.mpr (actualFiveValuationDenominator_ne_zero R a b p x h))

theorem actualFiveValuationOverlapPoint_read (a b : HROriginalKMRawAllExactPullbacks.OriginalPublishedFrameIndex)
    (p : R →+* F) (x : Option (Fin 4) → F)
    (h : ∀ j, actualFiveValuationMark a j ≠ actualFiveValuationMark b j → x j ≠ 0)
    (r : MvPolynomial (Option (Fin 4)) R) :
    actualFiveValuationOverlapPoint R a b p x h
      (algebraMap (MvPolynomial (Option (Fin 4)) R)
        (Localization.Away (actualFiveValuationDenominator R a b)) r) =
      MvPolynomial.eval₂Hom p x r :=
  IsLocalization.Away.lift_eq (g := MvPolynomial.eval₂Hom p x) (actualFiveValuationDenominator R a b)
    (isUnit_iff_ne_zero.mpr (actualFiveValuationDenominator_ne_zero R a b p x h)) r

#print axioms actualOriginalFiveValuationReframe
#print axioms actualFiveValuationOverlapPoint_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators

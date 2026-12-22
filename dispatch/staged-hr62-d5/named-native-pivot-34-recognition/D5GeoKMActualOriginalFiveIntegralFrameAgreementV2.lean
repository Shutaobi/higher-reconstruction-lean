import D5GeoKMActualOriginalFiveValuationReframe
import D5GeoKMOriginalValuationPairAgreement

/-! Original five frames carrying the same field point admit comparison
on the same common affine principal open already over the test ring:
all switched integral ratios are units there, not merely nonzero
after field extension. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.HROriginalValuationPair
open HROriginalKMRawAllExactPullbacks

universe u v w
variable {V : Type u} {F : Type v} [CommRing V] [Field F]
variable (ι : V →+* F) (inj : Function.Injective ι)
variable (a b : OriginalPublishedFrameIndex)
variable (x y : Option (Fin 4) → F) (r s : Option (Fin 4) → V)
variable (ha : ∀ j, pairChartRead ι (x j) (y j) (actualFiveValuationMark a j) (r j))
variable (hb : ∀ j, pairChartRead ι (x j) (y j) (actualFiveValuationMark b j) (s j))

include ι inj x y r s ha hb

theorem actualFiveValuationSameMark (j : Option (Fin 4))
    (h : actualFiveValuationMark a j = actualFiveValuationMark b j) :
    r j = s j := by
  have hs := hb j
  rw [← h] at hs
  exact pairChartRead_same ι inj (actualFiveValuationMark a j) (ha j) hs

theorem actualFiveValuationSwitchedMark (j : Option (Fin 4))
    (h : actualFiveValuationMark a j ≠ actualFiveValuationMark b j) :
    r j * s j = 1 :=
  pairChartRead_switch ι inj (actualFiveValuationMark a j) (actualFiveValuationMark b j) h (ha j) (hb j)

variable {R : Type w} [CommRing R]

theorem actualFiveValuationOverlapUnit (base : R →+* V) :
    IsUnit (MvPolynomial.eval₂Hom base r (actualFiveValuationDenominator R a b)) := by
  have h : MvPolynomial.eval₂Hom base r (actualFiveValuationDenominator R a b) *
      (∏ j ∈ actualFiveValuationFlipSlots a b, s j) = 1 := by
    rw [actualFiveValuationDenominator, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    rw [MvPolynomial.eval₂Hom_X']
    exact actualFiveValuationSwitchedMark ι inj a b x y r s ha hb j ((Finset.mem_filter.mp hj).2)
  exact isUnit_of_mul_eq_one _ _ h

#print axioms actualFiveValuationSameMark
#print axioms actualFiveValuationSwitchedMark
#print axioms actualFiveValuationOverlapUnit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators

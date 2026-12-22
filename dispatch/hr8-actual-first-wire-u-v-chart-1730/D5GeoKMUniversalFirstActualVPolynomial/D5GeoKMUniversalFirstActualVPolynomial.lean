import D5GeoKMUniversalSixthActualPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The original universal v-chart monic product identity, before any
localization. Here the common polynomial ratio indeterminate `oldUV`
is interpreted as U in the v-frame, not identified with V in the
opposite chart. The symmetric coefficients are the same ordered roots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def firstVParamProduct : OldUBase K := ∏ j : Fin 5, (oldURoot K j + oldUV K)
def firstVParamG : OldUBase K :=
  (oldUV K + oldUSigma K 1) * (oldUZ K - oldUV K ^ 2) -
    oldUSigma K 2 * oldUV K - oldUSigma K 3

private theorem oldUSigma_zero : oldUSigma K 0 = 1 := by
  rw [oldUSigma, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

theorem firstVParamProduct_sum :
    firstVParamProduct K = ∑ n ∈ Finset.range 6, oldUSigma K n * oldUV K ^ (5 - n) := by
  let W : Finset (Fin 5) := Finset.univ
  have hw : W.card = 5 := Fintype.card_fin 5
  change (∏ k ∈ W, (oldURoot K k + oldUV K)) = _
  calc
    _ = ∑ J ∈ W.powerset, (∏ k ∈ J, oldURoot K k) * oldUV K ^ (W \ J).card := by
      rw [Finset.prod_add (oldURoot K) (fun _ => oldUV K) W]
      simp only [Finset.prod_const]
    _ = _ := by
      rw [Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion, hw]
      apply Finset.sum_congr rfl
      intro n _
      rw [oldUSigma, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro J hJ
      have h := Finset.mem_powersetCard.mp hJ
      rw [Finset.card_sdiff_of_subset h.1, hw, h.2]

theorem firstVParamProduct_monic :
    firstVParamProduct K =
      oldUV K * oldUP K + oldUQ K - (oldUZ K + oldUV K ^ 2) * firstVParamG K := by
  rw [firstVParamProduct_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    oldUSigma_zero]
  unfold oldUP oldUQ firstVParamG
  ring

#print axioms firstVParamProduct_sum
#print axioms firstVParamProduct_monic

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

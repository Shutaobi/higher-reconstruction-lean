import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarPureWordLeibnizRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMapOfCleanWord21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMonomialProduct21

/-! The actual monomial differential obeys the same length bound once
the one-block differentials do. Mixed products below use proved
single-word multiplication bounds and the existing support reduction. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem rightClean_bound21 {n m' : ℕ} {x : NormalizedBlockAlgebra21 k u}
    (hx : x ∈ normalizedCobLengthAtMost21 k u n) (ys : List (CleanBlock21 u))
    (hy : (ys.map fun b => b.val.val.length).sum ≤ m') :
    x * normalizedCobCleanWord21 k u ys ∈ normalizedCobLengthAtMost21 k u (n+m') := by
  have h := normalizedCobLengthAtMost_map_of_cleanWord21 u
    (LinearMap.mulRight k (normalizedCobCleanWord21 k u ys)) n (n+m')
    (fun xs hx' => normalizedCobLengthAtMost_cleanMul21 u xs ys hx' hy)
  exact h hx

private theorem leftClean_bound21 {n m' : ℕ} (xs : List (CleanBlock21 u))
    (hx : (xs.map fun b => b.val.val.length).sum ≤ n) {y : NormalizedBlockAlgebra21 k u}
    (hy : y ∈ normalizedCobLengthAtMost21 k u m') :
    normalizedCobCleanWord21 k u xs * y ∈ normalizedCobLengthAtMost21 k u (n+m') := by
  have h := normalizedCobLengthAtMost_map_of_cleanWord21 u
    (LinearMap.mulLeft k (normalizedCobCleanWord21 k u xs)) m' (n+m')
    (fun ys hy' => normalizedCobLengthAtMost_cleanMul21 u xs ys hx hy')
  exact h hy

theorem normalizedCobDifferential_lengthCleanWord21 (st : StrictMinimal (susp J) u m)
    (hblock : ∀ b : CleanBlock21 u,
      normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b.val) ∈
        normalizedCobLengthAtMost21 k u b.val.val.length) (bs : List (CleanBlock21 u)) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs) ∈
      normalizedCobLengthAtMost21 k u ((bs.map fun b => b.val.val.length).sum) := by
  induction bs with
  | nil =>
    change normalizedCobDifferential21 u st 1 ∈ normalizedCobLengthAtMost21 k u 0
    rw [normalizedCobDifferential_atOne21]
    exact Submodule.zero_mem _
  | cons b bs ih =>
    let n := b.val.val.length
    let m' := (bs.map fun b => b.val.val.length).sum
    change normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u (b::bs)) ∈
      normalizedCobLengthAtMost21 k u (n+m')
    rw [normalizedCobDifferential_cleanCons21]
    have hL := rightClean_bound21 u (hblock b) bs (le_rfl : m' ≤ m')
    have hR : normalizedBlock21 (k:=k) u b.val *
        normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs) ∈
          normalizedCobLengthAtMost21 k u (n+m') := by
      have hb : normalizedBlock21 (k:=k) u b.val = normalizedCobCleanWord21 k u [b] :=
        (mul_one _).symm
      rw [hb]
      exact leftClean_bound21 u [b] (le_rfl : n ≤ n) ih
    refine Submodule.add_mem _ hL ?_
    unfold DiagonalWeights.twist
    split
    · exact hR
    · exact Submodule.neg_mem _ hR

#print axioms normalizedCobDifferential_lengthCleanWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

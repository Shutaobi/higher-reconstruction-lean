import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOneBlockDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21
import HigherReconstruction.DiagonalBRTVLiteralCOSDecodedSplitAt21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLeibniz21

/-! The very same normalized differential raises the integer degree
of a marked original block. The insertion and actual signed split
families lie in one common homogeneous submodule. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem projectedCobSplit_integral21 (st : StrictMinimal (susp J) u m)
    (w l r : List (Sigma J)) (h : (l,r) ∈ splits w) :
    projectedCobSplitAt21 (k:=k) u (l,r) ∈
      normalizedCobIntegralPiece21 k u (degree (susp J) w + 1 + 1) := by
  have hmul := normalizedCobIntegralPiece_mul21 u
    (projectedCobOneBlock_integral21 (k:=k) u st l) (projectedCobOneBlock_integral21 (k:=k) u st r)
  rw [blockSplitDegree21 w l r (mem_splits.mp h)] at hmul
  rw [projectedCobSplitAt21,projectedCobSplit_read21]
  exact (normalizedCobIntegralPiece21 k u _).smul_mem _ hmul

private theorem normalizedCobIntegral_sum21 {I : Type*}
    (n : ℤ) (F : I → NormalizedBlockAlgebra21 k u) (xs : List I)
    (h : ∀ i ∈ xs, F i ∈ normalizedCobIntegralPiece21 k u n) :
    (xs.map F).sum ∈ normalizedCobIntegralPiece21 k u n := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    exact (normalizedCobIntegralPiece21 k u n).add_mem
      (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem projectedCobBlockDifferential_integral21 (st : StrictMinimal (susp J) u m)
    (w : List (Sigma J)) :
    projectedCobBlockDifferential21 u m w ∈
      normalizedCobIntegralPiece21 k u (degree (susp J) w + 1 + 1) := by
  rw [projectedCobBlockDifferential_siteSums21]
  apply (normalizedCobIntegralPiece21 k u _).sub_mem
  · apply normalizedCobIntegral_sum21
    intro s hs
    obtain ⟨l,c,r⟩ := s
    exact projectedCobOneBlockLinear_integral21 u st (cosOriginalInsertAt_grade21 st.minimal hs)
  · apply normalizedCobIntegral_sum21
    rintro ⟨l,r⟩ h
    exact projectedCobSplit_integral21 u st w l r h

theorem normalizedCobDifferential_integralBlock21 (st : StrictMinimal (susp J) u m)
    (b : NonemptyBlock21 J) :
    normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b) ∈
      normalizedCobIntegralPiece21 k u (degree (susp J) b.val + 1 + 1) := by
  rw [normalizedCobDifferential_block21]
  exact projectedCobBlockDifferential_integral21 u st b.val

#print axioms projectedCobSplit_integral21
#print axioms projectedCobBlockDifferential_integral21
#print axioms normalizedCobDifferential_integralBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

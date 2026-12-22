import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarThreeOneCutCancellation21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarThroughTwo21

/-! The remaining terms in the three-letter one-cut cancellation lie
in the very same through-two-letter subcomplex. Unlike the uncut
insertion row, these are products of original singleton blocks. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobThroughTwo_singleMulEta21 (a : Sigma J) (v : Letters k (Sigma J)) :
    projectedCobOneBlock21 (k:=k) u [a] * normalizedCobEtaLinear21 k u v ∈ normalizedCobThroughTwo21 k u := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,mul_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add,mul_add]
    exact Submodule.add_mem _ hv hw
  | single b t =>
    rw [normalizedCobEtaLinear_single21,Algebra.mul_smul_comm]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_cut21 u a b)

theorem normalizedCobThroughTwo_etaMulSingle21 (v : Letters k (Sigma J)) (c : Sigma J) :
    normalizedCobEtaLinear21 k u v * projectedCobOneBlock21 (k:=k) u [c] ∈ normalizedCobThroughTwo21 k u := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,zero_mul]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add,add_mul]
    exact Submodule.add_mem _ hv hw
  | single a t =>
    rw [normalizedCobEtaLinear_single21,smul_mul_assoc]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_cut21 u a c)

theorem normalizedCobThreeOneCut_cancel_throughTwo21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st
      (koszulSign k (susp J a+1) • normalizedCobThreeLeftCut21 k u a b c +
        koszulSign k (susp J a+susp J b+1) • normalizedCobThreeRightCut21 k u a b c) ∈
      normalizedCobThroughTwo21 k u := by
  rw [normalizedCobThreeOneCut_cancel21]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (normalizedCobThroughTwo_singleMulEta21 u a (m [b,c]))))
    (Submodule.smul_mem _ _ (normalizedCobThroughTwo_etaMulSingle21 u (m [a,b]) c))

#print axioms normalizedCobThroughTwo_singleMulEta21
#print axioms normalizedCobThroughTwo_etaMulSingle21
#print axioms normalizedCobThreeOneCut_cancel_throughTwo21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

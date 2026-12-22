import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! The exact raw off-diagonal derivation on one actual bar block is
insertion followed by the block read, minus the tensor split operator.
The same equation holds on all finite original word coordinates.
Empty words give zero on both sides, not a unit term. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobWords_linear_ext21 {M : Type*} [AddCommMonoid M] [Module k M]
    {F G : Words k (Sigma J) →ₗ[k] M}
    (h : ∀ w : List (Sigma J), F (word w) = G (word w)) : F = G := by
  apply Finsupp.lhom_ext
  intro i r
  have e : (Finsupp.single i r : Words k (Sigma J)) = r • word (FreeMonoid.toList i) := by
    change MonoidAlgebra.single i r = r • MonoidAlgebra.single i (1:k)
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  change F (Finsupp.single i r) = G (Finsupp.single i r)
  rw [e,map_smul,map_smul,h]

theorem rawCobDifferential_oneBlock_word21 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    rawCobDifferential21 m (bareCobOneBlockLinear21 k (word w)) =
      bareCobOneBlockLinear21 k (insertionBar (susp J) m (word w)) -
        rawCobSplitOperator21 k J (word w) := by
  by_cases h : w = []
  · subst w
    have hJ : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by
      rw [bareCobOneBlock21,dif_pos rfl]
    have hB : insertionBar (susp J) m (word []) = 0 :=
      (insertionBar_word (susp J) m []).trans rfl
    have hS : rawCobSplitOperator21 k J (word []) = 0 := by
      rw [rawCobSplitOperator_word21]
      change bareCobSplit21 k ([] : List (Sigma J)) [] + 0 = 0
      rw [bareCobSplit21,hJ,zero_mul,smul_zero,zero_add]
    simp only [bareCobOneBlockLinear_word21,hJ,hB,hS,map_zero,sub_zero]
  · rw [bareCobOneBlockLinear_word21,bareCobOneBlock21,dif_neg h,rawCobDifferential_block21]
    exact bareCobBlockDifferential_tensorRead21 m w

theorem rawCobDifferential_oneBlockLinear21 (m : Ops k (Sigma J)) :
    (rawCobDifferential21 m).comp (bareCobOneBlockLinear21 k) =
      (bareCobOneBlockLinear21 k).comp (insertionBar (susp J) m) - rawCobSplitOperator21 k J :=
  rawCobWords_linear_ext21 (rawCobDifferential_oneBlock_word21 m)

#print axioms rawCobWords_linear_ext21
#print axioms rawCobDifferential_oneBlock_word21
#print axioms rawCobDifferential_oneBlockLinear21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

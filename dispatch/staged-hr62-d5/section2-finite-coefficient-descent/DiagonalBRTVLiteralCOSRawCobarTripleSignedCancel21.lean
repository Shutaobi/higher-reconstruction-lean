import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarTripleSignedAtoms21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarTripleSplits21

/-! Both iterated signed split reads on the original word coalgebra
are sums of the same three-block term. Permuting the actual two
nested split lists gives their equality without changing signs. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

private theorem rawCobSigned_sumFlatMap21 {I D V : Type*} [AddMonoid V]
    (xs : List I) (F : I → List D) (G : D → V) :
    ((xs.flatMap F).map G).sum = (xs.map fun i => ((F i).map G).sum).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem rawCobSigned_sumRight21 {I : Type*}
    (xs : List I) (F : I → RawBlockAlgebra21 k J) (a : k) (r : RawBlockAlgebra21 k J) :
    (a • (xs.map F).sum) * r = (xs.map fun i => (a • F i) * r).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,smul_add,add_mul,ih]

private theorem rawCobSigned_sumLeft21 {I : Type*}
    (xs : List I) (F : I → RawBlockAlgebra21 k J) (l : RawBlockAlgebra21 k J) :
    l * (xs.map F).sum = (xs.map fun i => l * F i).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem rawCobTripleSigned_leftRead21 (w : List (Sigma J)) :
    rawCobConvolutionProduct21 ((rawCobSplitOperator21 k J).comp (BarCoderivation.parity (susp J)))
      (bareCobOneBlockLinear21 k) (deconcat (word w)) =
        ((rawCobTripleSplitLeft21 w).map (rawCobTripleSignedTerm21 k)).sum := by
  rw [deconcat_word,map_list_sum,List.map_map,rawCobTripleSplitLeft21,rawCobSigned_sumFlatMap21]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨p,r⟩ _
  simp only [Function.comp_def,rawCobConvolutionProduct_tmul21,LinearMap.comp_apply,
    parity_word,map_smul,rawCobSplitOperator_word21,bareCobOneBlockLinear_word21,
    rawCobSigned_sumRight21,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,c⟩ h
  exact rawCobTripleSigned_leftAtom21 p l c r h

theorem rawCobTripleSigned_rightRead21 (w : List (Sigma J)) :
    rawCobConvolutionProduct21 (bareCobOneBlockLinear21 k)
      (rawCobSplitOperator21 k J) (deconcat (word w)) =
        ((rawCobTripleSplitRight21 w).map (rawCobTripleSignedTerm21 k)).sum := by
  rw [deconcat_word,map_list_sum,List.map_map,rawCobTripleSplitRight21,rawCobSigned_sumFlatMap21]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,p⟩ _
  simp only [Function.comp_def,rawCobConvolutionProduct_tmul21,bareCobOneBlockLinear_word21,
    rawCobSplitOperator_word21,rawCobSigned_sumLeft21,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨c,r⟩ _
  exact rawCobTripleSigned_rightAtom21 l c r

theorem rawCobSplitIteration_word21 (w : List (Sigma J)) :
    rawCobConvolutionProduct21 ((rawCobSplitOperator21 k J).comp (BarCoderivation.parity (susp J)))
      (bareCobOneBlockLinear21 k) (deconcat (word w)) =
    rawCobConvolutionProduct21 (bareCobOneBlockLinear21 k)
      (rawCobSplitOperator21 k J) (deconcat (word w)) :=
  (rawCobTripleSigned_leftRead21 (k:=k) w).trans
    (((rawCobTripleSplit_perm21 w).map (rawCobTripleSignedTerm21 k)).sum_eq.trans
      (rawCobTripleSigned_rightRead21 (k:=k) w).symm)

#print axioms rawCobTripleSigned_leftRead21
#print axioms rawCobTripleSigned_rightRead21
#print axioms rawCobSplitIteration_word21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

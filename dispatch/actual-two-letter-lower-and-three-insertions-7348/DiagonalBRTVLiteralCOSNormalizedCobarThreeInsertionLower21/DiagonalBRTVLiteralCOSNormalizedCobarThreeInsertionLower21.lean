import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarThroughTwo21

/-! For a fixed original three-letter word the actual projected bar
insertion lands in the checked through-two-letter span. No differential
is replaced by its top part without proving this lowering. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobThroughTwo_letterWord21 (v : Letters k (Sigma J)) (c : Sigma J) :
    projectedCobOneBlockLinear21 (k:=k) u (letter v * word [c]) ∈ normalizedCobThroughTwo21 k u := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,zero_mul,map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ hv hw
  | single a t =>
    rw [letter_single,smul_mul_assoc,← word_append,map_smul,projectedCobOneBlockLinear_word21]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_uncut21 u a c)

theorem normalizedCobThroughTwo_wordLetter21 (a : Sigma J) (v : Letters k (Sigma J)) :
    projectedCobOneBlockLinear21 (k:=k) u (word [a] * letter v) ∈ normalizedCobThroughTwo21 k u := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,mul_zero,map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add,mul_add,map_add]
    exact Submodule.add_mem _ hv hw
  | single b t =>
    rw [letter_single,Algebra.mul_smul_comm,← word_append,map_smul,projectedCobOneBlockLinear_word21]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_uncut21 u a b)

theorem normalizedCobInsertion_three_throughTwo21
    (hm : ContactDescent.Small.Minimal (susp J) m) (a b c : Sigma J) :
    projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word [a,b,c])) ∈
      normalizedCobThroughTwo21 k u := by
  have hs : insertionSites [a,b,c] =
      [([], [a], [b,c]), ([], [a,b], [c]), ([], [a,b,c], []),
        ([a], [b], [c]), ([a], [b,c], []), ([a,b], [c], [])] := rfl
  have hz (l r : List (Sigma J)) (v : Sigma J) : insertAt (susp J) m (l,[v],r) = 0 := by
    unfold insertAt
    rw [hm.unary v,map_zero,mul_zero,zero_mul,smul_zero]
  have hL : projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m ([],[a,b],[c])) ∈
      normalizedCobThroughTwo21 k u := by
    unfold insertAt
    rw [word_nil,one_mul,map_smul]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_letterWord21 u (m [a,b]) c)
  have hM : projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m ([],[a,b,c],[])) ∈
      normalizedCobThroughTwo21 k u := by
    unfold insertAt
    rw [word_nil,one_mul,mul_one,map_smul]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_eta21 u (m [a,b,c]))
  have hR : projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m ([a],[b,c],[])) ∈
      normalizedCobThroughTwo21 k u := by
    unfold insertAt
    rw [word_nil,mul_one,map_smul]
    exact Submodule.smul_mem _ _ (normalizedCobThroughTwo_wordLetter21 u a (m [b,c]))
  rw [insertionBar_word,hs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hz,zero_add,add_zero]
  rw [map_add,map_add]
  exact Submodule.add_mem _ hL (Submodule.add_mem _ hM hR)

#print axioms normalizedCobThroughTwo_letterWord21
#print axioms normalizedCobThroughTwo_wordLetter21
#print axioms normalizedCobInsertion_three_throughTwo21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

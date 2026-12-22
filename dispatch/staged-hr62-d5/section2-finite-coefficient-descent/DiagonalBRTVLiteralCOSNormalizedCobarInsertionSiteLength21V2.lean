import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21

/-! For one actual suspended tensor insertion site, minimality kills
the unary site. Every other site replaces at least two original
letters by one and its literal projected block lies one level lower
in the same clean-coordinate length filtration. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobLengthAtMost_projectedLetterSite21 (l r : List (Sigma J))
    (v : Letters k (Sigma J)) {n : ℕ} (h : l.length+1+r.length ≤ n) :
    projectedCobOneBlockLinear21 (k:=k) u (word l * letter v * word r) ∈
      normalizedCobLengthAtMost21 k u n := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,mul_zero,zero_mul,map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add,mul_add,add_mul,map_add]
    exact Submodule.add_mem _ hx hy
  | single a s =>
    rw [letter_single,Algebra.mul_smul_comm,smul_mul_assoc,← word_append,← word_append,
      map_smul,projectedCobOneBlockLinear_word21]
    have hl : (l++[a]++r).length ≤ n := by
      have hs : ([a] : List (Sigma J)).length = 1 := rfl
      simp only [List.length_append,hs]
      omega
    exact Submodule.smul_mem _ _ (normalizedCobLengthAtMost_projectedBlock21 u (l++[a]++r) hl)

theorem normalizedCobInsertionSite_lengthLower21
    (hm : ContactDescent.Small.Minimal (susp J) m) {w l v r : List (Sigma J)}
    (hsite : (l,v,r) ∈ insertionSites w) :
    projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m (l,v,r)) ∈
      normalizedCobLengthAtMost21 k u (w.length-1) := by
  obtain ⟨hword,hv⟩ := mem_insertionSites.mp hsite
  by_cases he : v.length = 1
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
    subst v
    unfold insertAt
    rw [hm.unary a,map_zero,mul_zero,zero_mul,smul_zero,map_zero]
    exact Submodule.zero_mem _
  · have hp : 0 < v.length := List.length_pos_iff.mpr hv
    have hb : 2 ≤ v.length := by omega
    have hn := congrArg List.length hword
    simp only [List.length_append] at hn
    have hl : l.length+1+r.length ≤ w.length-1 := by omega
    unfold insertAt
    rw [map_smul]
    exact Submodule.smul_mem _ _ (normalizedCobLengthAtMost_projectedLetterSite21 u l r (m v) hl)

#print axioms normalizedCobLengthAtMost_projectedLetterSite21
#print axioms normalizedCobInsertionSite_lengthLower21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

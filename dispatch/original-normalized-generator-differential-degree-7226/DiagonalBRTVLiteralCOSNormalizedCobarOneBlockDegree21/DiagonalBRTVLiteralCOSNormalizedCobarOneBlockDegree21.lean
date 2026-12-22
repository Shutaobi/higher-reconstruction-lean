import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21

/-! The actual one-block reader into the normalized quotient raises
the original suspended degree by one. Empty, unit, higher degenerate,
and clean blocks are read through precisely the original relations. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem projectedCobOneBlock_integral21 (st : StrictMinimal (susp J) u m) (w : List (Sigma J)) :
    projectedCobOneBlock21 (k:=k) u w ∈ normalizedCobIntegralPiece21 k u (degree (susp J) w + 1) := by
  by_cases h₀ : w = []
  · subst w
    rw [projectedCobOneBlock21,bareCobOneBlock21,dif_pos rfl,map_zero]
    exact (normalizedCobIntegralPiece21 k u _).zero_mem
  · by_cases hu : u ∈ w
    · by_cases h₁ : w = [u]
      · subst w
        have e : degree (susp J) [u] = -1 := by simpa [degree] using st.unit_degree ()
        have e' : degree (susp J) [u] + 1 = 0 := by omega
        rw [projectedCobOneBlock_unit21,e']
        exact normalizedCobIntegralPiece_one21 (k:=k) u
      · have hn : 2 ≤ w.length := by
          by_contra h
          have hp : 0 < w.length := List.length_pos_iff.mpr h₀
          have he : w.length = 1 := by omega
          obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
          have hmem : u ∈ [a] := by rw [← ha]; exact hu
          have ee : u = a := List.mem_singleton.mp hmem
          subst a
          exact h₁ ha
        rw [projectedCobOneBlock_nonempty21 u w h₀,normalizedBlock_high21 u ⟨w,h₀⟩ hu hn]
        exact (normalizedCobIntegralPiece21 k u _).zero_mem
    · let c : CleanBlock21 u := ⟨⟨w,h₀⟩,hu⟩
      rw [projectedCobOneBlock_nonempty21 u w h₀]
      change normalizedCobCleanWordCoordinates21 k u (normalizedBlock21 (k:=k) u c.val) ∈
        BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 (degree (susp J) w + 1)
      rw [normalizedCobCleanWordCoordinates_block21]
      have e : degree (normalizedCobCleanBlockDegree21 (u:=u)) [c] = degree (susp J) w + 1 := by
        simp [degree,normalizedCobCleanBlockDegree21,c]
      rw [← e]
      exact word_grade normalizedCobCleanBlockDegree21 [c]

theorem projectedCobOneBlockLinear_integral21 (st : StrictMinimal (susp J) u m)
    {n : ℤ} {x : Words k (Sigma J)} (hx : x ∈ BarTriangular.Homogeneous k (susp J) n) :
    projectedCobOneBlockLinear21 (k:=k) u x ∈ normalizedCobIntegralPiece21 k u (n+1) := by
  let f : FreeMonoid (Sigma J) → NormalizedBlockAlgebra21 k u :=
    fun z => projectedCobOneBlock21 (k:=k) u (FreeMonoid.toList z)
  have e : projectedCobOneBlockLinear21 (k:=k) u = Finsupp.linearCombination k f := by
    apply rawCobWords_linear_ext21
    intro w
    rw [projectedCobOneBlockLinear_word21]
    change projectedCobOneBlock21 (k:=k) u w =
      Finsupp.linearCombination k f (Finsupp.single (FreeMonoid.ofList w) (1:k))
    exact ((Finsupp.linearCombination_single (v:=f) k 1 (FreeMonoid.ofList w)).trans
      (one_smul _ _)).symm
  rw [e]
  apply combination_mem
  intro z hz
  have hg : degree (susp J) (FreeMonoid.toList z) = n := (Finsupp.mem_supported k x).mp hx hz
  rw [← hg]
  exact projectedCobOneBlock_integral21 (k:=k) u st (FreeMonoid.toList z)

#print axioms projectedCobOneBlock_integral21
#print axioms projectedCobOneBlockLinear_integral21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

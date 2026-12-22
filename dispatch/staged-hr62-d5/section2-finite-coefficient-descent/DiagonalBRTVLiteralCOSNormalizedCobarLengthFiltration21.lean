import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOneBlockDegree21

/-! Actual clean coordinates, counting the original letters within
each block (not the number of blocks). Projecting a single block
never increases this length, including the original unit relation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobCleanLetterLength21 (u : Sigma J) (w : FreeMonoid (CleanBlock21 u)) : ℕ :=
  ((FreeMonoid.toList w).map fun b => b.val.val.length).sum

def normalizedCobLengthAtMost21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    Submodule k (NormalizedBlockAlgebra21 k u) :=
  (Finsupp.supported k k {w : FreeMonoid (CleanBlock21 u) | normalizedCobCleanLetterLength21 u w ≤ n}).comap
    (normalizedCobCleanWordCoordinates21 k u).toLinearEquiv.toLinearMap

theorem mem_normalizedCobLengthAtMost21 (n : ℕ) (x : NormalizedBlockAlgebra21 k u) :
    x ∈ normalizedCobLengthAtMost21 k u n ↔
    ∀ w ∈ (normalizedCobCleanWordCoordinates21 k u x).support, normalizedCobCleanLetterLength21 u w ≤ n :=
  Finsupp.mem_supported k _

theorem normalizedCobLengthAtMost_cleanWord21 (bs : List (CleanBlock21 u)) {n : ℕ}
    (h : (bs.map fun b => b.val.val.length).sum ≤ n) :
    normalizedCobCleanWord21 k u bs ∈ normalizedCobLengthAtMost21 k u n := by
  apply (mem_normalizedCobLengthAtMost21 u n _).mpr
  intro w hw
  rw [normalizedCobCleanWordCoordinates_word21] at hw
  have he : w = FreeMonoid.ofList bs := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (a:=FreeMonoid.ofList bs) (b:=(1:k)) hw)
  subst w
  exact h

theorem normalizedCobLengthAtMost_one21 (n : ℕ) :
    (1 : NormalizedBlockAlgebra21 k u) ∈ normalizedCobLengthAtMost21 k u n :=
  normalizedCobLengthAtMost_cleanWord21 u [] (Nat.zero_le n)

theorem normalizedCobLengthAtMost_projectedBlock21 (w : List (Sigma J)) {n : ℕ} (h : w.length ≤ n) :
    projectedCobOneBlock21 (k:=k) u w ∈ normalizedCobLengthAtMost21 k u n := by
  by_cases h₀ : w = []
  · subst w
    rw [projectedCobOneBlock21,bareCobOneBlock21,dif_pos rfl,map_zero]
    exact Submodule.zero_mem _
  · by_cases hu : u ∈ w
    · by_cases h₁ : w = [u]
      · subst w
        rw [projectedCobOneBlock_unit21]
        exact normalizedCobLengthAtMost_one21 u n
      · have hn : 2 ≤ w.length := by
          by_contra h'
          have hp : 0 < w.length := List.length_pos_iff.mpr h₀
          have he : w.length = 1 := by omega
          obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
          have hmem : u ∈ [a] := by rw [← ha]; exact hu
          have ee : u = a := List.mem_singleton.mp hmem
          subst a
          exact h₁ ha
        rw [projectedCobOneBlock_nonempty21 u w h₀,normalizedBlock_high21 u ⟨w,h₀⟩ hu hn]
        exact Submodule.zero_mem _
    · let b : CleanBlock21 u := ⟨⟨w,h₀⟩,hu⟩
      have hb : projectedCobOneBlock21 (k:=k) u w = normalizedCobCleanWord21 k u [b] := by
        rw [projectedCobOneBlock_nonempty21 u w h₀]
        exact (mul_one (normalizedBlock21 (k:=k) u b.val)).symm
      rw [hb]
      exact normalizedCobLengthAtMost_cleanWord21 u [b] h

#print axioms mem_normalizedCobLengthAtMost21
#print axioms normalizedCobLengthAtMost_cleanWord21
#print axioms normalizedCobLengthAtMost_projectedBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

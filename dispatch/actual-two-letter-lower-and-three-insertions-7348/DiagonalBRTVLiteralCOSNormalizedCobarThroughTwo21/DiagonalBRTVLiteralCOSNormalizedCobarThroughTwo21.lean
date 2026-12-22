import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSingletonQuotient21

/-! The span of actual words through two original letters, including
the original singleton image, is preserved by the same normalized
differential. This is the lower piece for the fixed three-letter
calculation, not an assertion about every level of the filtration. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobTwoUncutGen21 (k : Type) [Field k] (u : Sigma J)
    (p : Sigma J × Sigma J) : NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlock21 (k:=k) u [p.1,p.2]

def normalizedCobTwoCutGen21 (k : Type) [Field k] (u : Sigma J)
    (p : Sigma J × Sigma J) : NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlock21 (k:=k) u [p.1] * projectedCobOneBlock21 (k:=k) u [p.2]

def normalizedCobThroughTwo21 (k : Type) [Field k] (u : Sigma J) : Submodule k (NormalizedBlockAlgebra21 k u) :=
  normalizedCobSingletonSpan21 k u ⊔
    (Submodule.span k (Set.range (normalizedCobTwoUncutGen21 k u)) ⊔
      Submodule.span k (Set.range (normalizedCobTwoCutGen21 k u)))

theorem normalizedCobThroughTwo_eta21 (x : Letters k (Sigma J)) :
    normalizedCobEtaLinear21 k u x ∈ normalizedCobThroughTwo21 k u := by
  have hx : normalizedCobEtaLinear21 k u x ∈ normalizedCobSingletonSpan21 k u := ⟨x,rfl⟩
  have h : normalizedCobSingletonSpan21 k u ≤ normalizedCobThroughTwo21 k u := le_sup_left
  exact h hx

theorem normalizedCobThroughTwo_uncut21 (a b : Sigma J) :
    projectedCobOneBlock21 (k:=k) u [a,b] ∈ normalizedCobThroughTwo21 k u := by
  have h : normalizedCobTwoUncutGen21 k u (a,b) ∈
      Submodule.span k (Set.range (normalizedCobTwoUncutGen21 k u)) :=
    Submodule.subset_span ⟨(a,b),rfl⟩
  have hh : Submodule.span k (Set.range (normalizedCobTwoUncutGen21 k u)) ≤
      normalizedCobThroughTwo21 k u := le_trans le_sup_left le_sup_right
  exact hh h

theorem normalizedCobThroughTwo_cut21 (a b : Sigma J) :
    projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b] ∈
      normalizedCobThroughTwo21 k u := by
  have h : normalizedCobTwoCutGen21 k u (a,b) ∈
      Submodule.span k (Set.range (normalizedCobTwoCutGen21 k u)) :=
    Submodule.subset_span ⟨(a,b),rfl⟩
  have hh : Submodule.span k (Set.range (normalizedCobTwoCutGen21 k u)) ≤
      normalizedCobThroughTwo21 k u := le_trans le_sup_right le_sup_right
  exact hh h

theorem normalizedCobThroughTwo_stable21 (st : StrictMinimal (susp J) u m) :
    normalizedCobThroughTwo21 k u ≤
      (normalizedCobThroughTwo21 k u).comap (normalizedCobDifferential21 u st) := by
  refine sup_le ?_ (sup_le ?_ ?_)
  · intro x hx
    change normalizedCobDifferential21 u st x ∈ normalizedCobThroughTwo21 k u
    rw [normalizedCobSingletonSpan_closed21 u st hx]
    exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro z ⟨p,rfl⟩
    change normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u [p.1,p.2]) ∈
      normalizedCobThroughTwo21 k u
    rw [normalizedCobDifferential_twoLetter21]
    exact (normalizedCobThroughTwo21 k u).add_mem (normalizedCobThroughTwo_eta21 u (m [p.1,p.2]))
      ((normalizedCobThroughTwo21 k u).smul_mem _ (normalizedCobThroughTwo_cut21 u p.1 p.2))
  · apply Submodule.span_le.mpr
    rintro z ⟨p,rfl⟩
    change normalizedCobDifferential21 u st
      (projectedCobOneBlock21 (k:=k) u [p.1] * projectedCobOneBlock21 (k:=k) u [p.2]) ∈
        normalizedCobThroughTwo21 k u
    rw [normalizedCobDifferential_cleanPairCut21]
    exact Submodule.zero_mem _

#print axioms normalizedCobThroughTwo_eta21
#print axioms normalizedCobThroughTwo_uncut21
#print axioms normalizedCobThroughTwo_cut21
#print axioms normalizedCobThroughTwo_stable21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.EquivFin

/-! The finite subcover is taken on the compact chart carrier, not on
the open chamber. Intersect the selected neighborhoods with its actual
interior only after choosing the finite subcover. The target really is
the original first-aerial chart domain. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

theorem cf31OriginalA8_compactInteriorFiniteCover31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (j : OpenChart ℝ b n → X) (V : ι → Set X)
    (U : ι → Set (Chart ℝ b n))
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (hV : ∀ i, IsOpen (V i)) (hc : (⋃ i, V i) = Set.univ)
    (hi : ∀ i (x : OpenChart ℝ b n), j x ∈ V i ↔ x.val ∈ f i '' U i)
    (ht : ∀ i, f i '' U i ⊆ actualRealChartDomain31 b n) :
    ∃ (m : ℕ) (k : Fin m → ι), Function.Injective k ∧
      (⋃ i, f (k i) '' U (k i)) = actualRealChartDomain31 b n := by
  have hh : (Set.univ : Set X) ⊆ ⋃ i, V i := hc.symm.subset
  obtain ⟨I, hI⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover V hV hh
  let e := Fintype.equivFin {i : ι // i ∈ I}
  let k : Fin (Fintype.card {i : ι // i ∈ I}) → ι := fun i => (e.symm i).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.symm.injective
  refine ⟨_, k, hk, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    exact ht (k i) hx
  · intro x hx
    have hp : (∀ i : Fin (b+1), 0 < (aerial x i).2) ∧
        Function.Injective (aerial x) ∧ StrictMono (fun i : Fin n => x (.inr i)) := hx
    let y : OpenChart ℝ b n := ⟨x, hp.1, hp.2.1, hp.2.2⟩
    have hmem := hI (Set.mem_univ (j y))
    rcases Set.mem_iUnion.1 hmem with ⟨i, hmem⟩
    rcases Set.mem_iUnion.1 hmem with ⟨hiI, hyi⟩
    have ex : k (e ⟨i, hiI⟩) = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hiI⟩)
    exact Set.mem_iUnion.2 ⟨e ⟨i, hiI⟩, ex.symm ▸ (hi i y).1 hyi⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_compactInteriorFiniteCover31

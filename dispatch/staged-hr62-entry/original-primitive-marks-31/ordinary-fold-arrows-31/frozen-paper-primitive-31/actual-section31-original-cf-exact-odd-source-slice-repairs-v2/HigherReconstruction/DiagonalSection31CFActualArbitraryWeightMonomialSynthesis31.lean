import HigherReconstruction.OddRoofPolyFinite
import HigherReconstruction.DiagonalNormalKeyAtom

/-! The actual homogeneous formal polyvector of one signed weight
is a finite sum of its original monomials. The weight may be
negative or zero. No positive-Grid cutoff is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

def exactFirstKeys31 (I : Type) [Fintype I] [DecidableEq I] {W : ℕ}
    (hW : 1 < W) (p c : ℤ) : Finset (Key I) :=
  (Set.finite_coe_iff.mp (finite_keys (I:=I) (d:=p) (c:=c) hW) :
    Set.Finite {j : Key I | Fits p (fun i => wt W i = c) j}).toFinset

theorem mem_exactFirstKeys31 {W : ℕ} (hW : 1 < W) (p c : ℤ) (j : Key I) :
    j ∈ exactFirstKeys31 I hW p c ↔ Fits p (fun i => wt W i = c) j :=
  Set.Finite.mem_toFinset _

theorem exactWeightActualMonomials31 {W : ℕ} (hW : 1 < W) (p c : ℤ)
    (x : slice k I W p c) :
    (∑ j ∈ exactFirstKeys31 I hW p c, Cut.keyAtom j (entry j x.val)) = x.val := by
  classical
  apply HigherReconstruction.OddRoof.DiscChart.Weight.ext
  intro j
  rw [map_sum]
  by_cases h : j ∈ exactFirstKeys31 I hW p c
  · rw [Finset.sum_eq_single_of_mem j h]
    · rw [Cut.entry_keyAtom,if_pos rfl]
    · intro i _ hi
      rw [Cut.entry_keyAtom,if_neg (Ne.symm hi)]
  · rw [Finset.sum_eq_zero]
    · exact (x.property j (fun hj => h ((mem_exactFirstKeys31 hW p c j).mpr hj))).symm
    · intro i hi
      have hne : j ≠ i := fun hij => h (hij.symm ▸ hi)
      rw [Cut.entry_keyAtom,if_neg hne]

#print axioms mem_exactFirstKeys31
#print axioms exactWeightActualMonomials31
end HigherReconstruction.OddRoof.DiscChart.Weight

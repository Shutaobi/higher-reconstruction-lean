import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Transfer a finite site sum to its literal duplicate-free roster.
The output may be empty, a singleton, or the two surviving sites. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

theorem cosSiteSum_eq_roster21 {A M : Type*} [AddCommMonoid M]
    (F : A → M) (xs rs : List A) (hx : xs.Nodup) (hr : rs.Nodup)
    (hsub : ∀ a ∈ rs, a ∈ xs)
    (hzero : ∀ a ∈ xs, a ∉ rs → F a = 0) :
    (xs.map F).sum = (rs.map F).sum := by
  classical
  have h : rs.toFinset ⊆ xs.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  calc
    _ = xs.toFinset.sum F := (List.sum_toFinset F hx).symm
    _ = rs.toFinset.sum F := (Finset.sum_subset h
      (fun a h₁ h₂ => hzero a (List.mem_toFinset.mp h₁) (fun q => h₂ (List.mem_toFinset.mpr q)))).symm
    _ = _ := List.sum_toFinset F hr

#print axioms cosSiteSum_eq_roster21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

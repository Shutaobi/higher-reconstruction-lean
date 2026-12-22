import HigherReconstruction.D5GeoPerturbed
import HigherReconstruction.D5GeoFilteredSplit

/-!
# Re-expression in corrected arrows, without introducing auxiliary loops

At each jet telescope the *original* letters, whose scalar coefficients
stay central. Keep the term with first letter Uⱼ and recurse on the
difference aⱼ−Uⱼ. This difference increases total order. The ordinary
telescoping remainder increases the second order without decreasing the
total. The sum of the two deficits is a natural number decreasing on
either call. Closed image then gives an exact expression, with the loss
of at most one unit of joint order.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)} {U : Edge → Space a}

theorem Tangent.error (h : Tangent a U) (j : Edge) :
    standard a j - U j ∈ depth a 2 := by
  simpa only [Pi.sub_apply,neg_sub] using (depth a 2).neg_mem (h.2 j)

set_option maxHeartbeats 680000 in
theorem retelescope (h : Tangent a U) (k n : ℕ) {r s : ℕ} {z y : Space a}
    (hz : z ∈ depth a r) (hy : y ∈ depth a s) (le : k+1 ≤ r+s) :
    onRight (ideal K) a y z ∈ approx U k n := by
  generalize he : (n-(r+s))+(n-s) = d
  induction d using Nat.strong_induction_on generalizing r s z y with
  | h d ih =>
    by_cases hd : n ≤ r+s
    · apply (le_sup_right : depth a n ≤ approx U k n)
      exact proj_cut _ _ (antitone _ _ hd (deep_bracket hz hy))
    obtain ⟨f,u,hu,e⟩ := split_high hz
    rw [e,map_add,map_sum,map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (Submodule.sum_mem _ ?_)
    · intro i _
      rw [map_smul,onRight_apply,show vertex a i = (stdD a).E i from rfl,
        Diagram.proj_vtx,smul_zero]
      exact Submodule.zero_mem _
    intro j _
    rw [onRight_apply,bracket_prod,map_add]
    refine Submodule.add_mem _ ?_
      (ih (n-(r-1+(s+1))+(n-(s+1))) (by omega) (r:=r-1) (s:=s+1)
        (z:=u j) (y:=y*standard a j) (hu j) (in_cut_mul hy (standard_one a j)) (by omega) rfl)
    have deep := in_cut_mul (hu j) hy
    change onRight (ideal K) a (u j*y) (standard a j) ∈ _
    rw [show standard a j = U j + (standard a j - U j) by abel,map_add]
    refine Submodule.add_mem _ (one_term h.1 k n j (antitone _ _ (by omega : k ≤ r-1+s) deep)) ?_
    exact ih (n-(2+(r-1+s))+(n-(r-1+s))) (by omega) (r:=2) (s:=r-1+s)
      (z:=standard a j-U j) (y:=u j*y) (h.error j) deep (by omega) rfl

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

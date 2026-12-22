import HigherReconstruction.GCCyclic

/-!
# Transport of the minimal potential condition across arbitrary coordinates
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

omit [Fintype J] in
theorem bouquet_closed (w : List J) :
    HigherReconstruction.CompletedGinzburg.Closed (bouquet J) w := by
  refine ⟨PUnit.unit,?_,Subsingleton.elim _ _⟩
  suffices hs : ∀ v, (bouquet J).Composable v w from hs _
  intro v
  induction w generalizing v with
  | nil => trivial
  | cons a w ih => exact ⟨Subsingleton.elim _ _,ih _⟩

omit [Fintype J] in
theorem minimal_iff (x : Free k J) : Normal (bouquet J) (asFormal x).val ↔ Van 3 x := by
  constructor
  · intro h w hw
    change (asFormal x).val w.length w = 0
    rw [minimal _ h _ hw];rfl
  · intro hx n
    by_cases h : n < 3
    · rw [vanish_piece x hx n h]
      exact Submodule.zero_mem _
    · suffices homogeneous k (order J) n ≤ cycles (bouquet J) k n from this ((asFormal x).property n)
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      rw [weightLength] at hw
      exact Submodule.subset_span ⟨w,bouquet_closed w,hw,by omega,rfl⟩

def potential {W : Series k J} (h : Normal (bouquet J) W) : Free k J :=
  (⟨W,graded _ _ h⟩ : Formal k J)

theorem transport_normal {W : Series k J} (h : Normal (bouquet J) W)
    (F : Free k J ≃ₐ[k] Free k K) :
    Normal (bouquet K) (asFormal (F (potential h))).val := by
  apply (minimal_iff _).mpr
  rw [←power_iff,(freePres k J).equiv_iff F,power_iff]
  exact (minimal_iff _).mp h

#print axioms minimal_iff
#print axioms transport_normal
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi

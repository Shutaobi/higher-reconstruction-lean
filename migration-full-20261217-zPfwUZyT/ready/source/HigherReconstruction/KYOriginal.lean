import HigherReconstruction.KYGrade

/-!
# Reading the coefficients of the included original-arrow algebra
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

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

theorem c_rename (l : J → K) (hl : Function.Injective l) (x : Free k J) (w : List J) :
    c k (w.map l) (rename k l x) = c k w x := by
  have hclose := truncate_close (w.length+1) x
  have h := order_map (rename k l) hclose (w.map l) (by simp)
  have g := hclose w (Nat.lt_succ_self _)
  rw [map_sub,map_sub,sub_eq_zero] at h
  rw [map_sub,sub_eq_zero] at g
  rw [h,g,Chain.truncate,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul,map_smul,map_smul,rename_mono,mono_eval,mono_eval]
  by_cases he : w=t
  · rw [he,if_pos rfl,if_pos rfl]
  · rw [if_neg (show w.map l ≠ t.map l from fun h => he (List.map_injective_iff.mpr hl h)),if_neg he]

theorem series_incl (x : Free k J) :
    series k J (unpack k J (incl k J x)) = (asFormal x).val := by
  apply eq_of_read (series_valid _) (asFormal x).property
  rw [read_series]
  funext w
  exact c_rename (original (I:=Vtx.{u})) (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) x w

#print axioms series_incl
end KY
end HigherReconstruction.PCDual.GZ.Jacobi

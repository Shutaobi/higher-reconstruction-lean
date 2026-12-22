import HigherReconstruction.D5GeoBack

/-!
# Vanishing cocentre class with fixed leading term

Extract the entire linear part of any reverse-corner solution and subtract
the moment. What remains is again an exact solution, strictly above degree
one in the auxiliary filtration.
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

open Edge
variable {a : Weyl.Vec (Base K)}

theorem standard_moment (a : Weyl.Vec (Base K)) :
    moment (standard a) = π (ideal K) a μ := by
  simp [moment,oriented,bracket,standard,μ,term,arr,rev]

theorem normalized_solution (low : ∀ i, a i ∈ ideal K ^ 2)
    {β : Weyl.Vec K} (lead : HasLeading a β) (nd : Weyl.momentE β ≠ 0)
    (y : Space a) (p : Edge → Space a) (bp : Back a p) (sol : flux (standard a) p = y)
    (hi : y - π (ideal K) a μ ∈ depth a 3) :
    ∃ r : Edge → Space a, Back a r ∧ Deep a 2 r ∧
      moment (standard a) + flux (standard a) r = y := by
  obtain ⟨s,hs⟩ := nonlinear bp
  have h : flux (standard a) (p-principal a s) = y - π (ideal K) a (weighted (net s)) := by
    rw [flux_sub,sol,standard,principal_weight]
  have hr := deep_flux (standard_one a) hs
  rw [h] at hr
  have hx : π (ideal K) a (weighted (net s)-μ) ∈ depth a 3 := by
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using (depth a 3).sub_mem hi hr
  have f := normalized_edges low lead nd hx
  have hw : weighted (net s) = μ := by
    rw [weighted,f u₁ rfl,f u₂ rfl,f Edge.plus rfl,f Edge.minus rfl]
    simp [μ]
  refine ⟨_,bp.sub (principal_back a s),hs,?_⟩
  rw [standard_moment,h,hw,add_sub_cancel]

theorem diag_high {z : Weyl.Vec (Base K)} {n : ℕ} (hz : ∀ i, z i ∈ ideal K ^ n) :
    diagA (ideal K) a z ∈ depth a n := by
  have hd (i : V) : Weyl.momentE z i ∈ ideal K ^ n := by
    fin_cases i <;> first | exact (ideal K ^ n).sub_mem (hz _) (hz _) |
      exact (ideal K ^ n).add_mem (hz _) (hz _)
  have hx (i : V) : Weyl.momentE z i • vertex a i ∈ depth a n := in_cut_scalar (hd i) _
  simp only [diagA,diag,map_add,map_smul]
  exact (depth a n).add_mem ((depth a n).add_mem ((depth a n).add_mem
    ((depth a n).add_mem (hx 0) (hx 1)) (hx 2)) (hx 3)) (hx 4)

variable [CharZero K]

theorem higher_discrepancy (c : K) :
    evaluated c - π (ideal K) (x K) μ ∈ depth (x K) 3 := by
  have hz (i : V) : (Weyl.diskArc c - x K) i ∈ ideal K ^ 3 := by
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using
      (ideal K ^ 3).sub_mem (has_leading c i) (has_leading (0:K) i)
  have hd := diag_high (a:=x K) (z:=Weyl.diskArc c - x K) hz
  have e := diag_sum (ideal K) (x K) (Weyl.diskArc c-x K) (x K)
  rw [sub_add_cancel] at e
  rw [shifted,equation]
  change diagA _ _ _ - _ - diagA _ _ _ ∈ _
  rw [e,sub_right_comm,add_sub_cancel_right]
  exact (depth (x K) 3).sub_mem hd
    ((depth (x K) 3).smul_mem _ (antitone (ideal K) (x K) (by decide : 3≤6) (cycle_level 0)))

theorem first_correction (c : K) :
    ∃ r : Edge → Target K, Back (x K) r ∧ Deep (x K) 2 r ∧
      moment (standard (x K)) + flux (standard (x K)) r = evaluated c := by
  obtain ⟨p,hp,bp⟩ := initial_decomposition c
  exact normalized_solution (low 0) (has_leading 0) nondegenerate _ p bp hp (higher_discrepancy c)


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

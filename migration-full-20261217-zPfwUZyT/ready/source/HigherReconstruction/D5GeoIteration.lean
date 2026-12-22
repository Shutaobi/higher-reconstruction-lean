import HigherReconstruction.D5GeoRetelescope
import HigherReconstruction.D5GeoQuadratic
import HigherReconstruction.D5GeoRescaled

/-! # Increasing the order of a correction and building a single coherent tower -/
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
variable {a : Weyl.Vec (Base K)} {U p : Edge → Space a}

set_option maxHeartbeats 880000 in
theorem quadratic_solution (h : Tangent a U) {m : ℕ} (hm : 2 ≤ m)
    (hb : Back a p) (hp : Deep a m p) :
    ∃ q, Back a q ∧ Deep a (m+1) q ∧ flux U q = quadratic p := by
  apply exact_via
  intro n
  have one (j : Edge) : bracket (p (rev j)) (p j) ∈ approx U (m+1) n := by
    rw [← back_bracket hb]
    rw [← show ∀ z y : Space a, onRight (ideal K) a y z = (stdD a).proj (bracket z y) from fun _ _ => rfl]
    exact retelescope h (m+1) n (hp (rev j)) (hp j) (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (one u₁) (one u₂)) (one Edge.plus)) (one Edge.minus)

structure Stage (a : Weyl.Vec (Base K)) (y : Space a) (n : ℕ) where
  U : Edge → Space a
  p : Edge → Space a
  reg : Tangent a U
  back : Back a p
  order : Deep a (n+2) p
  equation : moment U + flux U p = y

namespace Stage
variable {y : Space a} {n : ℕ}

theorem solution (s : Stage a y n) :
    ∃ q, Back a q ∧ Deep a (n+1+2) q ∧
      moment (adjust s.U s.p) + flux (adjust s.U s.p) q = y := by
  have hn : 2 ≤ n+2 := by omega
  obtain ⟨q,hb,hq,he⟩ := quadratic_solution (change_tangent s.reg s.back hn s.order)
    hn s.back s.order
  exact ⟨q,hb,hq,by rw [he,corrected_moment,s.equation,sub_add_cancel]⟩

def advance (s : Stage a y n) : Stage a y (n+1) where
  U := adjust s.U s.p
  p := s.solution.choose
  reg := change_tangent s.reg s.back (by omega) s.order
  back := s.solution.choose_spec.1
  order := s.solution.choose_spec.2.1
  equation := s.solution.choose_spec.2.2

def tower (s : Stage a y 0) : ∀ n, Stage a y n
  | 0 => s
  | i+1 => (tower s i).advance

theorem step (s : Stage a y 0) (i : ℕ) (j : Edge) :
    (s.tower (i+1)).U j - (s.tower i).U j ∈ depth a (i+2) := by
  change (s.tower i).U j + correctionTerm (s.tower i).p j - (s.tower i).U j ∈ _
  rw [add_sub_cancel_left]
  exact deep_change (s.tower i).order j

theorem error (s : Stage a y n) : y - moment s.U ∈ depth a n := by
  have e : flux s.U s.p ∈ depth a (0+(n+2)) :=
    deep_flux (fun _ => in_cut_zero _) s.order
  have h : flux s.U s.p = y - moment s.U := eq_sub_iff_add_eq'.mpr s.equation
  rw [← h]
  exact antitone _ _ (by omega : n ≤ 0+(n+2)) e

end Stage

theorem tangent_standard (a : Weyl.Vec (Base K)) : Tangent a (standard a) := by
  refine ⟨fun j => ⟨(stdD a).source j,(stdD a).target j⟩,?_⟩
  intro j; simp

theorem start [CharZero K] (c : K) : Nonempty (Stage (x K) (evaluated c) 0) := by
  obtain ⟨p,hb,hp,e⟩ := first_correction c
  exact ⟨⟨_,p,tangent_standard _,hb,hp,e⟩⟩


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

import HigherReconstruction.PeifferCountPacket
import HigherReconstruction.HHBarKoszulPoint

/-! # Source fibre in the suspended integer grading -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300

open Characteristic.Unfold
variable {J : ℤ → Type} [∀ n, Fintype (J n)] (n : ℤ)

def send : (J n → k) →ₗ[k] Letters k (Sigma J) :=
  family fun j => Finsupp.single ⟨n,j⟩ 1

theorem send_spec (a : J n → k) (j : J n) :
    send n a ⟨n,j⟩ = a j := by
  have h (i : J n) : (Sigma.mk n i : Sigma J) = ⟨n,j⟩ ↔ i = j :=
    ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, by rintro rfl;rfl⟩
  change (∑ i : J n, a i • Finsupp.single (Sigma.mk n i : Sigma J) (1:k)) ⟨n,j⟩ = _
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply,h,eq_comm]

theorem send_mem (a : J n → k) :
    send n a ∈ Fiber k (susp J) (n-1) := by
  change ∑ i : J n, a i • Finsupp.single (Sigma.mk n i : Sigma J) (1:k) ∈ _
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported k _ (show susp J ⟨n,j⟩ = n-1 from rfl)

theorem send_onto (x : Letters k (Sigma J)) (hx : x ∈ Fiber k (susp J) (n-1)) :
    ∃ a, send n a = x := by
  let a (j : J n) := x ⟨n,j⟩
  refine ⟨a,Finsupp.ext ?_⟩
  rintro ⟨r,j⟩
  by_cases h : r = n
  · subst r
    exact send_spec n a j
  · have ne : susp J ⟨r,j⟩ ≠ n-1 := by change r-1 ≠ n-1; omega
    have aux (y : Letters k (Sigma J)) (hy : y ∈ Fiber k (susp J) (n-1)) :
        y ⟨r,j⟩ = 0 :=
      not_ne_iff.mp fun nz => ne (fiber_iff.mp hy _ (Finsupp.mem_support_iff.mpr nz))
    rw [aux _ (send_mem n a),aux _ hx]

#print axioms send_onto

end HigherReconstruction.ContactDescent.Small.Bridge


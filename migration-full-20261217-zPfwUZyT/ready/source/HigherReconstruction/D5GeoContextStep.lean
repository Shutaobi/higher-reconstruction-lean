import HigherReconstruction.D5GeoContextLift

/-! # Lifting a relation with one additional surrounding letter -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

namespace Change
variable {C : Change K} {a b : Weyl.Vec (Base K)} {N n : ℕ} {y p : P K}

theorem lifted_member (hy : y ∈ context b N n)
    (d : C.action p - y ∈ context b N (n+1)) : C.action p ∈ context b N n := by
  simpa using (context b N n).add_mem (next_le d) hy

theorem Lift.time (h : C.Lift a b N n y) (hy : y ∈ context b N n) :
    C.Lift a b N (n+1) (τ K*y) := by
  obtain ⟨p,hp,op,d⟩ := h
  refine ⟨τ K*p,Ideal.mul_mem_left _ _ hp,?_,?_⟩
  · simpa only [Nat.add_comm 1 (n+2)] using product τ_small op
  rw [action_scalar_left]
  have r := attach_many_left C.delta (lifted_member hy d)
  have s := attach_left τ_small d
  rw [sub_mul] at r
  rw [mul_sub] at s
  simpa only [sub_add_sub_cancel] using (context b N (n+2)).add_mem r s

theorem Lift.suffix (h : C.Lift a b N n y) (hy : y ∈ context b N n) (j : Edge) :
    C.Lift a b N (n+1) (y*arrow j) := by
  obtain ⟨p,hp,op,d⟩ := h
  refine ⟨p*arrow j,Ideal.mul_mem_right _ _ hp,product (m:=n+2) (n:=1) op (arrows_high _),?_⟩
  rw [action_right_arrow]
  have r := attach_many_right (lifted_member hy d) (C.tangent j)
  have s := attach_right d (arrows_high j)
  rw [mul_sub] at r
  rw [sub_mul] at s
  simpa only [sub_add_sub_cancel] using (context b N (n+2)).add_mem r s

theorem Lift.prepend (h : C.Lift a b N n y) (hy : y ∈ context b N n)
    (g : C.Compatible a b) (hN : 3≤N) (j : Edge) :
    C.Lift a b N (n+1) (arrow j*y) := by
  obtain ⟨p,hp,op,d⟩ := h
  refine ⟨arrow j*p,Ideal.mul_mem_left _ _ hp,?_,?_⟩
  · simpa only [Nat.add_comm 1 (n+2)] using product (m:=1) (arrows_high j) op
  have r := attach_many_left (C.tangent j) (lifted_member hy d)
  have s := attach_left (arrows_high j) d
  have e := C.prefix_error g.center g.target hN j op
  rw [discrepancy_apply] at e
  rw [sub_mul] at r
  rw [mul_sub] at s
  simpa only [sub_add_sub_cancel] using
    (context b N (n+2)).add_mem e ((context b N (n+2)).add_mem r s)

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

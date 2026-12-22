import HigherReconstruction.D5GeoContextStep

/-! # Convergence of inverse descent in each jet -/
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
variable {C : Change K} {a b : Weyl.Vec (Base K)} {N n : ℕ}

theorem Compatible.layers (g : C.Compatible a b) (hN : 3≤N)
    {y : P K} (hy : y ∈ context b N n) : C.Lift a b N n y := by
  induction n generalizing y with
  | zero => exact g.initial hN hy
  | succ n ih =>
    rw [context] at hy
    obtain ⟨_,zw,e,he,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp zw
    refine Lift.add (Lift.add ?_ ?_) (trivial_lift he)
    · refine Submodule.mul_induction_on hz ?_ (fun _ _ i j => Lift.add i j)
      intro p hp q hq
      obtain ⟨r,u,_,_,d⟩ := left_split (n:=0) hp
      rw [d,add_mul,Finset.sum_mul,mul_assoc]
      have h := (context b N n).mul_mem_left r hq
      refine Lift.add ((ih h).time h) (Lift.sum _ _ ?_)
      intro j
      rw [mul_assoc]
      have h' := (context b N n).mul_mem_left (u j) hq
      exact (ih h').prepend h' g hN j
    · refine Submodule.mul_induction_on hw ?_ (fun _ _ i j => Lift.add i j)
      intro p hp q hq
      obtain ⟨r,u,_,_,d⟩ := right_split (n:=0) hq
      rw [d,mul_add,Finset.mul_sum,← mul_assoc,right_τ,← left_τ,mul_assoc]
      have h := (context b N n).mul_mem_right r hp
      refine Lift.add ((ih h).time h) (Lift.sum _ _ ?_)
      intro j
      rw [← mul_assoc]
      have h' := (context b N n).mul_mem_right (u j) hp
      exact (ih h').suffix h' j

theorem Compatible.approximate (g : C.Compatible a b) (hN : 3≤N)
    {y : P K} (hy : y ∈ closed (ideal K) b) (n : ℕ) :
    ∃ p ∈ closed (ideal K) a, y-C.action p ∈ context b N n := by
  induction n with
  | zero => exact ⟨0,Submodule.zero_mem _,by rw [map_zero,sub_zero];exact original hy⟩
  | succ n ih =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,_,e⟩ := g.layers hN h
    refine ⟨p+q,Submodule.add_mem _ hp hq,?_⟩
    rw [map_add,← sub_sub]
    simpa only [neg_sub] using (context b N (n+1)).neg_mem e

theorem Compatible.reflects_closed (g : C.Compatible a b)
    {p : P K} (h : C.action p ∈ closed (ideal K) b) : p ∈ closed (ideal K) a := by
  apply (vanish _ _ _).mp
  apply closed_zero
  intro n
  obtain ⟨q,hq,r⟩ := g.approximate (N:=n+3) (by omega) h n
  have t := context_high g.target (by omega : n+2 ≤ n+3) r
  rw [← map_sub] at t
  refine (mem_cut _ _ _ _).mpr ⟨_,anti (by omega : n≤n+2) (C.reflects t),?_⟩
  rw [map_sub,(vanish _ _ _).mpr hq,sub_zero]

theorem Compatible.exact_kernel (g : C.Compatible a b) (p : P K) :
    C.action p ∈ closed (ideal K) b ↔ p ∈ closed (ideal K) a :=
  ⟨g.reflects_closed,fun h => (vanish _ _ _).mp (C.closed_zero_eval a b g.center g.kills p h)⟩

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

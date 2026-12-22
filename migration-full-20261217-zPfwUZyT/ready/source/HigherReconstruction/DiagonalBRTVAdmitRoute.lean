import HigherReconstruction.DiagonalBRTVAdmitShift
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L : Table.{u,v,w} k S}

theorem Pretriangulated.full (L : Table.{u,v,w} k S) {J : Type w} (l : J → S)
    (h : Function.Surjective l) : (L.full l).Pretriangulated ↔ L.Pretriangulated := by
  constructor
  · rintro ⟨s,c⟩
    constructor
    · intro X n
      obtain ⟨x,rfl⟩ := h X
      obtain ⟨y,e⟩ := s x n
      exact ⟨l y,e⟩
    · intro X Y
      obtain ⟨x,rfl⟩ := h X
      obtain ⟨y,rfl⟩ := h Y
      intro f
      obtain ⟨z,t,e,ht⟩ := c x y f
      refine ⟨l z,⟨t.f,t.i,t.h,t.dh⟩,e,?_⟩
      intro T
      obtain ⟨w,rfl⟩ := h T
      exact ht w
  · rintro ⟨s,c⟩
    constructor
    · intro x n
      obtain ⟨y,e⟩ := s (l x) n
      obtain ⟨v,rfl⟩ := h y
      exact ⟨v,e⟩
    · intro x y f
      obtain ⟨z,t,e,ht⟩ := c (l x) (l y) f
      obtain ⟨v,rfl⟩ := h z
      exact ⟨v,⟨t.f,t.i,t.h,t.dh⟩,e,fun w => ht (l w)⟩

#print axioms Pretriangulated.full
end Table

namespace Route

theorem pre {C D : Category.{u,v,w} k} (r : Route C D) : C.dg.Pretriangulated ↔ D.dg.Pretriangulated := by
  let J := {a : C.Obj × D.Obj // r.carries a.1 a.2}
  let l : J → C.Obj := fun a => a.val.1
  let s : J → D.Obj := fun a => a.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,h⟩ := r.total.1 x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hs : Function.Surjective s := by
    intro y
    obtain ⟨x,h⟩ := r.total.2 y
    exact ⟨⟨(x,y),h⟩,rfl⟩
  exact (Table.Pretriangulated.full C.dg l hl).symm.trans
    ((Table.Path.pre (r.restrict l s (fun t => t.property))).trans (Table.Pretriangulated.full D.dg s hs))

#print axioms pre

end Route
end HigherReconstruction.PointRecovery.Morita
end

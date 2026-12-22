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

namespace Hull

variable (K : S)

theorem pre (h : L.Pretriangulated) :
    (L.full (fun x : Subtype (L.Hull K) => x.val)).Pretriangulated := by
  constructor
  · intro x i
    obtain ⟨y,a,b,ha,hb⟩ := h.1 x.val i
    exact ⟨⟨y,.summand (n:=i) ⟨a,b,ha⟩ x.property⟩,a,b,ha,hb⟩
  · intro x y f
    obtain ⟨z,c,e,hc⟩ := h.2 x.val y.val f
    exact ⟨⟨z,.cone ⟨c,hc⟩ x.property y.property⟩,⟨c.f,c.i,c.h,c.dh⟩,e,
      fun t => hc t.val⟩

/-- Generation also holds internally: restricting a representable
test to fewer labels still gives a quasi-isomorphism at each one. -/
theorem generator (x : Subtype (L.Hull K)) :
    (L.full (fun x : Subtype (L.Hull K) => x.val)).Hull ⟨K,.base⟩ x := by
  rcases x with ⟨x,hx⟩
  induction hx with
  | base => exact .base
  | @summand X Y i e y ih =>
    exact .summand (Y:=⟨Y,y⟩) (n:=i) e ih
  | @cone X Y Z e x y ih jh =>
    obtain ⟨c,hc⟩ := e
    refine .cone (X:=⟨X,x⟩) (Y:=⟨Y,y⟩) ?_ ih jh
    exact ⟨⟨c.f,c.i,c.h,c.dh⟩,fun t => hc t.val⟩

#print axioms pre
#print axioms generator
end Hull
end Table
end HigherReconstruction.PointRecovery.Morita
end

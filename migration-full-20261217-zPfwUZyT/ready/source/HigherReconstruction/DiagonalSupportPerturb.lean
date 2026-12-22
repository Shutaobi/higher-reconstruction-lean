import HigherReconstruction.DiagonalSupportRecovery
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


structure Perturb (U : Probe A p) extends Even U where
  a : Module.End (Periodic A) U.space
  raised : ∀ n x, x ∈ U.obj.part n → a x ∈ U.obj.part (n+1)
  anti : ∀ x, U.obj.D (a x) = -a (U.obj.D x)
  exchange : ∀ x, v (a x) = a (v x)
  square_a : ∀ x, a (a x) = 0
  square_v : ∀ x, v (v x) = 0

namespace Perturb
variable (w : Perturb U)

def changed : Object A (Periodic A) U.space p where
  part := U.obj.part
  D := U.obj.D + w.a.comp w.v
  homogeneous n x hx := (U.obj.part _).add_mem (U.obj.homogeneous _ _ hx)
    (w.raised _ _ (w.grade n x hx))
  square x := by
    change U.obj.D (U.obj.D x + w.a (w.v x)) + w.a (w.v (U.obj.D x + w.a (w.v x))) = _
    rw [map_add,w.anti,U.obj.square,map_add,w.comm,w.exchange,w.square_v,
      map_zero,add_zero,neg_add_cancel_right]

def object : Probe A p where
  space := U.space
  obj := w.changed
  frame := {idx:=U.frame.idx,b:=U.frame.b,w:=U.frame.w,grade:=U.frame.grade}

def after : Even w.object where
  v := w.v
  grade := w.grade
  comm x := by
    change w.v (U.obj.D x + w.a (w.v x)) = U.obj.D (w.v x) + w.a (w.v (w.v x))
    rw [map_add,w.comm,w.exchange]

theorem differential (x : U.space) : w.object.obj.D x = U.obj.D x + w.a (w.v x) := rfl

theorem shrinks (x : U.space) : w.a (w.object.obj.D x) = -U.obj.D (w.a x) := by
  rw [w.differential,map_add,w.square_a,add_zero,w.anti,neg_neg]

#print axioms object
#print axioms shrinks
end Perturb
end Cones
end HigherReconstruction.PointRecovery
end

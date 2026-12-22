import HigherReconstruction.DiagonalBRTVRegrade
import HigherReconstruction.DiagonalBRTVTest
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

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V X Y Z T : Probe A p}
open ConeTransport

namespace Regrade
variable (r : Regrade X U) (e : Cones.Extension U V)

def first : Ar X V 0 := ⟨e.f.comp r.g.toLinearMap,by
  intro n x hx
  rw [add_zero]
  have q := e.grade _ _ ((r.part n x).mp hx)
  rw [show n + -1 + 1=n by omega] at q
  exact q⟩

theorem df : (H X V).d 0 (r.first e) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [hom_apply]
  change V.obj.D (e.f (r.g x)) - e.f (r.g (X.obj.D x)) = 0
  have h := e.anti (r.g x)
  rw [r.anti,map_neg] at h
  exact sub_eq_zero.mpr (neg_add_eq_zero.mp h).symm

def second : Ar V e.join 0 := ⟨LinearMap.inr _ _ _,by
  intro n v hv
  rw [add_zero]
  exact ⟨Submodule.zero_mem _,hv⟩⟩

theorem di : (H V e.join).d 0 (second e) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [hom_apply]
  apply sub_eq_zero.mpr
  change (U.obj.D 0,e.f 0 + V.obj.D v) = (0,V.obj.D v)
  rw [map_zero,map_zero,zero_add]

def null : Ar X e.join (-1) :=
  ⟨(LinearMap.inl _ _ _).comp r.g.toLinearMap,by
    intro n x hx
    exact ⟨(r.part n x).mp hx,Submodule.zero_mem _⟩⟩

theorem dh : (H X e.join).d (-1) (r.null e) =
    op (zero_add 0) (second e) (r.first e) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [hom_apply,twist,if_neg (by decide),sub_neg_eq_add]
  change (U.obj.D (r.g x),e.f (r.g x)+V.obj.D 0) + (r.g (X.obj.D x),0) =
    (0,e.f (r.g x))
  rw [r.anti,map_zero,add_zero]
  exact Prod.ext (neg_add_cancel _) (add_zero _)

def standard : (factors p φ).dg.Test X V e.join where
  f := ⟨r.first e,r.df e⟩
  i := ⟨second e,di e⟩
  h := r.null e
  dh := r.dh e

#print axioms standard
end Regrade

end Slice
end HigherReconstruction.PointRecovery.Morita
end

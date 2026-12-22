import HigherReconstruction.DiagonalBRTVComplete
import HigherReconstruction.DiagonalFibreProjection
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

/-- Ring of degree zero endomorphisms, without the cycle condition. -/
def zeroEnd (U : Probe (R k I) p) : Subalgebra (R k I) (Module.End (Periodic (R k I)) U.space) where
  carrier := homPart U.obj U.obj 0
  algebraMap_mem' a := by
    intro n x hx
    rw [add_zero]
    exact Submodule.smul_mem _ a hx
  mul_mem' {a b} ha hb := by
    exact (product (U:=U) (V:=U) (L:=U) (zero_add 0) ⟨b,hb⟩ ⟨a,ha⟩).property
  one_mem' := (idMap U).property
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb

def cycles (U : Probe (R k I) p) : Subring (zeroEnd U) where
  carrier := {x | (Maps U U).d 0 x = 0}
  one_mem' := closed_id U
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change (Maps U U).d 0 x = 0 at hx
    change (Maps U U).d 0 y = 0 at hy
    show (Maps U U).d 0 ((x : (Maps U U).X 0)+y) = 0
    rw [map_add,hx,hy,add_zero]
  neg_mem' {x} hx := by
    change (Maps U U).d 0 x = 0 at hx
    show (Maps U U).d 0 (-(x : (Maps U U).X 0)) = 0
    rw [map_neg,hx,neg_zero]
  mul_mem' {x y} hx hy := by
    change (Maps U U).d 0 x = 0 at hx
    change (Maps U U).d 0 y = 0 at hy
    show (Maps U U).d 0 (product (zero_add 0) y x) = 0
    rw [product_d (zero_add 0) y x hy,hx,map_zero]

theorem cycle_iff (x : zeroEnd U) :
    x ∈ cycles U ↔ (Maps U U).d 0 x = 0 := Iff.rfl

theorem cycle_commutes {x : zeroEnd U} (hx : x ∈ cycles U) (v : U.space) :
    U.obj.D (x.val v) = x.val (U.obj.D v) := by
  have h := congrArg (fun z : (Maps U U).X 1 => z.val v) ((cycle_iff x).mp hx)
  dsimp only at h
  rw [hom_apply] at h
  exact sub_eq_zero.mp h

#print axioms zeroEnd
#print axioms cycles
#print axioms cycle_commutes
end HigherReconstruction.PointRecovery.Projector
end

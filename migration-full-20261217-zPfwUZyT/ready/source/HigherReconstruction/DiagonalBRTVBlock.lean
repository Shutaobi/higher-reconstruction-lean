import HigherReconstruction.DiagonalBRTVDual
import HigherReconstruction.DiagonalBRTVTrim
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

variable {x : zeroEnd U}
local notation "S" => Periodic (R k I)

namespace Column
variable (c : Column x) (C : Coordinates c.trim)

def cons : (Option C.idx → S) →ₗ[S] U.space where
  toFun v := v none • c.vector + C.join (fun i => v (some i))
  map_add' v w := by
    have e : (fun i => (v+w) (some i)) =
        (fun i => v (some i)) + (fun i => w (some i)) := rfl
    rw [e,map_add,Pi.add_apply,add_smul]
    abel
  map_smul' a v := by
    have e : (fun i => (a • v) (some i)) = a • (fun i => v (some i)) := rfl
    rw [e,map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_add]

def scan : U.space →ₗ[S] (Option C.idx → S) where
  toFun v i := i.elim (c.f v) (C.take v)
  map_add' v w := by
    funext i
    cases i with
    | none => exact c.f.map_add _ _
    | some i => exact congrFun (C.take.map_add v w) i
  map_smul' a v := by
    funext i
    cases i with
    | none => exact c.f.map_smul _ _
    | some i => exact congrFun (C.take.map_smul a v) i

theorem erase (g : x*x=x) : C.take c.vector = 0 := by
  rw [← C.fix_take,c.kill g,map_zero]

theorem extra (v : C.idx → S) : c.f (C.join v) = 0 := by
  rw [← C.fix_join,c.zero]

theorem back (g : x*x=x) (v : Option C.idx → S) : c.scan C (c.cons C v) = v := by
  funext i
  cases i with
  | none =>
    change c.f (v none • c.vector + C.join _) = v none
    rw [map_add,map_smul,c.eval,smul_eq_mul,mul_one,c.extra C,add_zero]
  | some i =>
    change C.take (v none • c.vector + C.join _) i = v (some i)
    rw [map_add,map_smul,c.erase C g,smul_zero,zero_add,C.back]

theorem front (v : U.space) : c.cons C (c.scan C v) = x.val v := by
  change c.f v • c.vector + C.join (C.take v) = _
  rw [C.projector,c.trim_apply,add_sub_cancel]

#print axioms back
#print axioms front
end Column
end HigherReconstruction.PointRecovery.Projector
end

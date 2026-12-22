import HigherReconstruction.DiagonalBRTVPivot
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
variable (c : Column x)

def vector := x.val (U.frame.b c.j)

theorem grade_vector : c.vector ∈ U.obj.part (-U.frame.w c.j) :=
  degree x (basis_degree U c.j)

theorem eval : c.f c.vector = 1 := c.one

def trim : zeroEnd U :=
  ⟨x.val - c.f.smulRight c.vector,by
    intro n v hv
    rw [add_zero,LinearMap.sub_apply,LinearMap.smulRight_apply]
    exact Submodule.sub_mem _ (degree x hv)
      (hom_smul c.grade_vector (c.grade n v hv) (by omega))⟩

theorem trim_apply (v : U.space) : c.trim.val v = x.val v - c.f v • c.vector := rfl

theorem zero (v : U.space) : c.f (c.trim.val v) = 0 := by
  rw [trim_apply,map_sub,c.through,map_smul,c.eval,smul_eq_mul,mul_one,sub_self]

theorem eqn (g : x*x=x) : x.val c.vector = c.vector := idem_apply g _

theorem kill (g : x*x=x) : c.trim.val c.vector = 0 := by
  rw [trim_apply,c.eqn g,c.eval,one_smul,sub_self]

theorem kills_column : c.trim.val (U.frame.b c.j) = 0 := by
  rw [trim_apply,← c.through,c.one,one_smul]
  exact sub_self _

theorem preserves (v : U.space) (h : x.val v = 0) : c.trim.val v = 0 := by
  rw [trim_apply,← c.through,h,map_zero,zero_smul,sub_zero]

theorem trim_fixed (g : x*x=x) (v : U.space) :
    x.val (c.trim.val v) = c.trim.val v := by
  rw [trim_apply,map_sub,map_smul,idem_apply g,c.eqn g]

theorem idem (g : x*x=x) : c.trim*c.trim = c.trim := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change c.trim.val (c.trim.val v) = c.trim.val v
  rw [trim_apply,c.trim_fixed g,c.zero,zero_smul,sub_zero]

#print axioms kills_column
#print axioms preserves
#print axioms idem
end Column
end HigherReconstruction.PointRecovery.Projector
end

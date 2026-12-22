import HigherReconstruction.PeifferNodeAxisBody

/-! # Transport of the equation and its principal ideal, on the same four axes -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries DiagonalMixed
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
  {b : I → MvPowerSeries I k} {F : MvPowerSeries I k}

abbrev TargetRing (F : MvPowerSeries I k) := MvPowerSeries I k ⧸ Ideal.span {F}

namespace Marking
variable (m : Marking b)
set_option maxHeartbeats 1100000

theorem four_sum (h : Splits F b) :
    F = X (m.e (y k)) * X (m.e (z k)) + X (m.e (sq k)) * X (m.e (sq k)) + m.residual := by
  unfold Splits at h
  rw [←h,←Equiv.sum_comp m.e (fun i => X i * b i),
    Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  change X (m.e (sq k)) * b (m.e (sq k)) +
    (X (m.e (y k)) * b (m.e (y k)) + (X (m.e (z k)) * b (m.e (z k)) +
      ∑ i : Line k, X (m.e (some (some (some i)))) * b (m.e (some (some (some i)))))) = _
  rw [m.square,m.left,m.right,mul_zero,zero_add,Fintype.sum_unique]
  unfold residual
  rw [←add_assoc,add_comm (_ * X (m.e (sq k)))]
  rfl

theorem equation (h : Splits F b) : m.disk (Residual.perturbed m.body) = F := by
  rw [m.four_sum h,Residual.perturbed,map_add,
    show PowerSeries.C (PowerSeries.C (PowerSeries.C m.body)) = Sing.baseLine m.body from rfl,
    m.named,Division.relation,Division.uv,map_mul PowerSeries.C,map_sub,map_mul,map_mul,
    disk_w,disk_u,disk_v,mul_neg,sub_neg_eq_add,add_comm (_ * X (m.e (sq k)))]

theorem principal (h : Splits F b) :
    (Residual.ideal m.body).map m.disk.toRingHom = Ideal.span {F} := by
  rw [Residual.ideal,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun g : MvPowerSeries I k => Ideal.span {g}) (m.equation h)

def chart (h : Splits F b) : Residual.LocalModel m.body ≃ₐ[k] TargetRing F :=
  Ideal.quotientEquivAlg _ _ m.disk (m.principal h).symm

theorem chart_mk (h : Splits F b) (x : Residual.Disk k) :
    m.chart h (Ideal.Quotient.mk (Residual.ideal m.body) x) =
      Ideal.Quotient.mk (Ideal.span {F}) (m.disk x) := rfl

#print axioms equation
#print axioms chart
#print axioms chart_mk
end Marking
end HigherReconstruction.ResidueDual.Node.Chart


import HigherReconstruction.PeifferNodeSkewLin
import HigherReconstruction.PeifferNodeParameters
import HigherReconstruction.PeifferNodeLocalBase
import HigherReconstruction.PeifferKoszulPoint
import HigherReconstruction.HHPeriodSummand

/-! # The completed node, its generator and its endomorphism algebra
all have depth at least three, witnessed by the same sequence. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Recognition.Periodic
universe u
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
attribute [local instance] HigherReconstruction.Periodic.Cat.finite_prod
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)

def DepthChart [IsLocalRing r.base] : Prop :=
  Depth.AtLeast r.base r.base 3 ∧ Depth.AtLeast r.base r.V 3 ∧
  Depth.AtLeast r.base r.anti 3 ∧ Depth.AtLeast r.base r.E 3

namespace Reflection
variable {r} [NeZero (2:k)] [IsLocalRing r.base]

theorem depth_of_axes (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)
    (inj : Function.Injective (r.b*·)) : DepthChart r := by
  haveI := r.finite
  haveI := nonzero P
  haveI : Module.Finite r.base S := Module.Finite.equiv r.split
  haveI : Module.Finite r.base r.E := Module.Finite.equiv (coordinateEquiv P)
  have ws := weak_source P stable inj
  have wv := Depth.weak_retract _ r.split.toLinearMap r.split.symm.toLinearMap
    r.split.symm_apply_apply ws
  have wm := Depth.weak_retract _ (LinearMap.inr r.base r.base r.anti)
    (LinearMap.snd r.base r.base r.anti) (fun _ => rfl) wv
  have wr := Depth.weak_retract _ (LinearMap.inl r.base r.base r.anti)
    (LinearMap.fst r.base r.base r.anti) (fun _ => rfl) wv
  have we := Depth.weak_retract (M:=S × S) (N:=r.E) (parameters stable) (coordinateEquiv P).symm.toLinearMap
    (coordinateEquiv P).toLinearMap (coordinateEquiv P).apply_symm_apply
    (Depth.weak_product (M:=S) (N:=S) (parameters stable) ws ws)
  have h := parameters_closed stable
  exact ⟨⟨parameters stable,rfl,h,Depth.regular_of_weak _ h wr⟩,
    ⟨parameters stable,rfl,h,Depth.regular_of_weak _ h wv⟩,
    ⟨parameters stable,rfl,h,Depth.regular_of_weak _ h wm⟩,
    ⟨parameters stable,rfl,h,Depth.regular_of_weak (M:=r.E) _ h we⟩⟩

end Reflection
open PowerSeries
def Deep (k : Type u) [Field k] : Prop :=
  letI := fixed_local k
  DepthChart (reflection k)

theorem node_depth (k : Type u) [Field k] [NeZero (2:k)] : Deep k := by
  letI := fixed_local k
  apply Reflection.depth_of_axes (axes k) (Reflection.stable_axis k)
  have nz : (reflection k).b ≠ 0 := by
    intro h
    have e := congrArg constantCoeff h
    rw [map_zero] at e
    exact X_ne_zero (by rw [← e]; exact (constantCoeff_C _).symm)
  exact fun _ _ e => mul_left_cancel₀ nz e

#print axioms Reflection.depth_of_axes
#print axioms node_depth
end HigherReconstruction.ResidueDual.Node

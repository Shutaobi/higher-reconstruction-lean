import HigherReconstruction.D5GeoKernelBar
/-! Both actions on the balanced kernel. Since the two outer factors
have degree zero, there is no sign to insert on the right. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

variable (s : (balanced W).Choice)

omit [Nontrivial W.words.fragment.H0] in
theorem lift_coeff (a : W.words.fragment.H0) :
    (fullH0 W).symm a = cls (full W) 0 (coeff W (s.σ a)) := by
  apply (fullH0 W).injective
  rw [LinearEquiv.apply_symm_apply,coeff_mk]
  exact (s.lift a).symm

theorem left (a : W.words.fragment.H0) (x : LinearMap.ker (balanced W).bd) :
    negative W ((Kernel.actions s).left a x) =
      multiply ((fullH0 W).symm a) (negative W x) rfl := by
  obtain ⟨z,rfl⟩ := representatives W x
  change negative W (W.words.fragment.projectCycles (leftZ W (s.σ a) z)) = _
  rw [negative_mk,left_words,negative_mk,lift_coeff W s,multiply_cls]
  rfl

theorem right (x : LinearMap.ker (balanced W).bd) (a : W.words.fragment.H0) :
    negative W ((Kernel.actions s).right x a) =
      multiply (negative W x) ((fullH0 W).symm a) rfl := by
  obtain ⟨z,rfl⟩ := representatives W x
  change negative W (W.words.fragment.projectCycles (rightZ W (s.σ a) z)) = _
  rw [negative_mk,right_words,negative_mk,lift_coeff W s,multiply_cls]
  rfl

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry

import HigherReconstruction.HFMap

/-!
# End depth alone does not imply base change, even for a t-torsion-free module
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



namespace TestIdeal
open Cech.Time
variable {x y t : R}

theorem not_lift (h : Weak R [y,x,t]) (proper : 1 ∉ I t x)
    (p : Module.End R (Mod t (I t x)))
    (hx : p (reduce t _ (X t x)) = reduce t _ (X t x))
    (ht : p (reduce t _ (T t x)) = 0)
    (f : Module.End R (I t x)) : cut t f ≠ p := by
  rintro rfl
  obtain ⟨a,ha⟩ := scalar_map h f
  rw [cut_apply,←ha] at hx ht
  obtain ⟨w,hw⟩ := (Cech.Time.zero _ _).mp ht
  obtain ⟨v,hv⟩ := (Cech.Time.zero _ _).mp (show
      reduce t _ (a • X t x - X t x) = 0 by rw [map_sub,hx,sub_self])
  have aw : w.val = a := regular_head h
    ((congrArg Subtype.val hw : t*w.val = a*t).trans (mul_comm _ _))
  have hx' : x * (a-1) ∈ part [t] R := by
    refine (one_part _).mpr ⟨v.val,?_⟩
    rw [mul_sub,mul_one,mul_comm x]
    exact congrArg Subtype.val hv
  have d := h.1.2 _ hx'
  have ha' : a ∈ I t x := aw ▸ w.property
  have hb : a-1 ∈ I t x :=
    (Depth.cons x [t] _).mpr ⟨_,d,0,by rw [smul_zero,add_zero]⟩
  exact proper (by simpa using (I t x).sub_mem ha' hb)

theorem counter [IsLocalRing R] (h : Weak R [y,x,t])
    (ht : t ∈ maximalIdeal R) (hx : x ∈ maximalIdeal R) :
    Cech.Time.Regular t (I t x) ∧ Weak (Module.End R (I t x)) [y,x,t] ∧
      ¬ Function.Surjective (fun f : Module.End R (I t x) => cut t f) := by
  let e := LinearEquiv.ofBijective (LinearMap.lsmul R (I t x)) (end_equiv h)
  refine ⟨time h,Depth.Trace.retract e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext e.apply_symm_apply) _ h,?_⟩
  have ne : (1:R) ∉ I t x := by
    intro bad
    obtain ⟨b,c,hc⟩ := (factors _).mp bad
    have one : (1:R) ∈ maximalIdeal R := by
      rw [←hc]
      exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_right b ht)
        ((maximalIdeal R).mul_mem_right c hx)
    exact one isUnit_one
  obtain ⟨p,px,pt⟩ := genuine h
  intro surj
  obtain ⟨f,hf⟩ := surj p
  exact not_lift h ne p px pt f hf

#print axioms not_lift
#print axioms counter
end TestIdeal

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift


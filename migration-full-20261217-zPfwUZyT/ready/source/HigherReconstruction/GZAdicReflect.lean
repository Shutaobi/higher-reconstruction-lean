import HigherReconstruction.GZAdicQuotient
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (hf : Function.Surjective f)

include hf in
theorem comap_radical (h : RingHom.ker f ≤ radical A) :
    Ideal.comap f (radical B) = radical A := by
  apply le_antisymm
  · intro a ha
    change f a ∈ radical B at ha
    have k := TwoSidedIdeal.mem_asIdeal.mp ha
    apply TwoSidedIdeal.mem_asIdeal.mpr
    rw [TwoSidedIdeal.mem_jacobson_iff]
    intro y
    obtain ⟨w,hw⟩ := (TwoSidedIdeal.mem_jacobson_iff.mp k) (f y)
    rw [TwoSidedIdeal.mem_bot] at hw
    obtain ⟨z,rfl⟩ := hf w
    have he : z*y*a+z-1 ∈ RingHom.ker f := by
      change f _ = 0
      simpa only [map_mul,map_add,map_sub,map_one] using hw
    have hr := TwoSidedIdeal.mem_asIdeal.mp (h he)
    obtain ⟨v,hv⟩ := (TwoSidedIdeal.mem_jacobson_iff.mp hr) 1
    rw [TwoSidedIdeal.mem_bot] at hv
    refine ⟨v*z,?_⟩
    rw [TwoSidedIdeal.mem_bot]
    simpa only [mul_one,mul_sub,mul_add,sub_add_cancel,←mul_assoc] using hv
  · exact Ideal.map_le_iff_le_comap.mp (map_radical f hf)

#print axioms comap_radical
end HigherReconstruction.PCDual.GZ.AdicRadical


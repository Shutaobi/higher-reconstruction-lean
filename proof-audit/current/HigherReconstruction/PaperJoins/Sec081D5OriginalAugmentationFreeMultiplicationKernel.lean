import HigherReconstruction.GISymbols
import HigherReconstruction.D5GeoCechColumnQuotient

/-! Multiplication through the actual free summand of the completed augmentation
range. The test is on all tensors, not on a single rank-one generator.
The geometric push is required to be faithful, not onto. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap
open FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
set_option autoImplicit false
universe u
variable {R E Λ M : Type u} [CommRing R]
    [Ring E] [Ring Λ] [Algebra R E] [Algebra R Λ] [AddCommGroup M] [Module R M]

/-- The domain is (1-p)Ap ⊗ pA(1-p); multiplication is in the source order. -/
def physicalCutProduct22 (R : Type u) [CommRing R] {A : Type u} [Ring A] [Algebra R A] (p : A) :
    Cech.Time.fixed (R:=R) (1-p) p ⊗[R] Cech.Time.fixed (R:=R) p (1-p) →ₗ[R] A :=
  TensorProduct.lift ((LinearMap.mul R A).compl₁₂
    (Cech.Time.fixed (R:=R) (1-p) p).subtype
    (Cech.Time.fixed (R:=R) p (1-p)).subtype)

/-- For the paper put i := Cech.base (Local.BaseRing c) j, e := both c (T.E none).
No inverse to u and no comparison of stable endomorphism rings is used. -/
theorem originalCompletedFreeProductKernel22 (i : Λ →ₐ[R] E)
    (u : i.range →ₐ[R] Module.End R (R × M)) (e : Λ)
    (free : u (i.rangeRestrict e) = (C R M).e) (faith : Function.Injective u)
    (z : Cech.Time.fixed (R:=R) (1-i.rangeRestrict e) (i.rangeRestrict e) ⊗[R]
      Cech.Time.fixed (R:=R) (i.rangeRestrict e) (1-i.rangeRestrict e)) :
    physicalCutProduct22 R (i.rangeRestrict e) z = 0 ↔
      ∀ m : M, (u (physicalCutProduct22 R (i.rangeRestrict e) z) (0,m)).2 = 0 := by
  let p := i.rangeRestrict e
  let f := 1-p
  let μ := physicalCutProduct22 R p
  change μ z = 0 ↔ ∀ m : M, (u (μ z) (0,m)).2 = 0
  have mark : u p = (C R M).e := free
  have pp : p*p=p := faith (by rw [map_mul,mark,(C R M).e_idem])
  have ff : f*f=f := by
    change (1-p)*(1-p)=1-p
    rw [sub_mul,one_mul,mul_sub,mul_one,pp,sub_self,sub_zero]
  have fixedZ : f * μ z * f = μ z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,mul_zero,zero_mul]
    | tmul l r =>
      simp only [μ,physicalCutProduct22,TensorProduct.lift.tmul]
      change f * (l.val*r.val) * f = l.val*r.val
      have hl := (Cech.Time.mem_fixed (R:=R) f p l.val).mp l.property
      have hr := (Cech.Time.mem_fixed (R:=R) p f r.val).mp r.property
      have fl : f*l.val=l.val := calc
        _ = f*(f*l.val*p) := congrArg (fun a => f*a) hl.symm
        _ = (f*f)*l.val*p := by simp only [mul_assoc]
        _ = l.val := by rw [ff,hl]
      have rf : r.val*f=r.val := calc
        _ = (p*r.val*f)*f := congrArg (fun a => a*f) hr.symm
        _ = p*r.val*(f*f) := mul_assoc _ _ _
        _ = r.val := by rw [ff,hr]
      calc
        _ = (f*l.val)*(r.val*f) := by simp only [mul_assoc]
        _ = _ := by rw [fl,rf]
    | add x y hx hy => rw [map_add,mul_add,add_mul,hx,hy]
  have ue : u f = 1-(C R M).e := by
    change u (1-p) = _
    rw [map_sub,map_one,mark]
  constructor
  · intro h m
    simp only [h,map_zero]
    rfl
  · intro h
    have hc : clip (u (μ z)) = 0 := LinearMap.ext h
    have hs : push (clip (u (μ z))) = u (μ z) := by
      simpa only [push_clip,push_one,map_mul,ue] using congrArg u fixedZ
    apply faith
    rw [←hs,hc,map_zero]
    apply LinearMap.ext
    rintro ⟨r,m⟩
    rfl

#print axioms originalCompletedFreeProductKernel22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap

import HigherReconstruction.D5GeoOddUnits

/-!
Conjugation by a homogeneous unit on the even algebra. An odd
unit automatically has odd inverse, and the entire odd space
is freely generated on either side.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace Fold

theorem inverse_odd (X : Fold K R W) (h : Wˣ) (odd : h.val ∈ X.B) :
    (h⁻¹ : Wˣ).val ∈ X.B := by
  obtain ⟨a,b,bm,e⟩ := X.split (h⁻¹ : Wˣ).val
  have m : h.val * (X.i a + b) = 1 := by rw [← e]; exact Units.mul_inv h
  obtain ⟨r,hr⟩ := X.pair odd bm
  have zero : X.i a = 0 := by
    have eq : X.i (1-r) = h.val * X.i a := by
      rw [map_sub,map_one,hr]
      rw [mul_add] at m
      exact sub_eq_of_eq_add m.symm
    have g := X.disjoint _ (eq.symm ▸ X.right odd a)
    rw [g,map_zero] at eq
    calc
      X.i a = (h⁻¹ : Wˣ).val * (h.val * X.i a) := by rw [← mul_assoc,Units.inv_mul h,one_mul]
      _ = 0 := by rw [← eq,mul_zero]
  rw [e,zero,zero_add]
  exact bm

theorem odd_coordinates (X : Fold K R W) (h : Wˣ) (odd : h.val ∈ X.B)
    {y : W} (hy : y ∈ X.B) : ∃ a : R, X.i a * h.val = y := by
  obtain ⟨a,ha⟩ := X.pair hy (X.inverse_odd h odd)
  exact ⟨a,by rw [ha,mul_assoc,Units.inv_mul h,mul_one]⟩

theorem shift (X : Fold K R W) (h : Wˣ) (odd : h.val ∈ X.B) :
    ∃ α : R ≃ₐ[K] R, ∀ a : R, X.i (α a) * h.val = h.val * X.i a := by
  choose p hp using fun a => X.odd_coordinates h odd (X.right odd a)
  have unique (a b : R) (g : X.i a*h.val=X.i b*h.val) : a=b := by
    apply X.inj
    simpa only [mul_assoc,Units.mul_inv h,mul_one] using congrArg (· * (h⁻¹ : Wˣ).val) g
  let f : R →ₐ[K] R :=
    { toFun := p
      map_zero' := unique _ _ (by rw [hp,map_zero,zero_mul,mul_zero])
      map_one' := unique _ _ (by rw [hp,map_one,one_mul,mul_one])
      map_add' := fun a b => unique _ _ (by rw [hp,map_add,map_add,mul_add,add_mul,hp,hp])
      map_mul' := fun a b => unique _ _ (by rw [hp,map_mul,map_mul,mul_assoc,hp,← mul_assoc (X.i (p a)),hp,mul_assoc])
      commutes' := fun k => unique _ _ (by rw [hp,X.i.commutes,Algebra.commutes]) }
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      change p a=p b at e
      have eq : h.val * X.i a = h.val * X.i b := by rw [← hp,← hp,e]
      apply X.inj
      simpa only [← mul_assoc,Units.inv_mul h,one_mul] using congrArg ((h⁻¹ : Wˣ).val * ·) eq
    · intro a
      obtain ⟨b,hb⟩ := X.pair (X.inverse_odd h odd) (X.left a odd)
      exact ⟨b,unique (p b) a (by rw [hp,hb,← mul_assoc,Units.mul_inv h,one_mul])⟩
  exact ⟨AlgEquiv.ofBijective f bij,hp⟩

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry

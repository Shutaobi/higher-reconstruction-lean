import HigherReconstruction.D5GeoBaseChange

/-!
# The geometric critical point and its centered equation

All coefficients, including the sign of the translation, come from
the original five arcs. The centered equation below is multiplied by
a local unit; its third factor is nonzero at the point.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

variable (σ : Generic K →+* L) (c : K)

omit [CharZero K] in
theorem center_ne : σ (A c) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (A_ne c)

theorem product_ne : σ (genericP c) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (P_ne_zero c)

theorem singular_iff (x y z : L) :
    critical σ c x y z ↔ x = 0 ∧ y = σ (A c) ∧ y*z + σ (genericP c) = 0 := by
  have h₂ := two_ne σ
  constructor
  · rintro ⟨h,hx,hy,hz⟩
    have x0 := (mul_eq_zero.mp hx).resolve_left h₂
    have z0 := (mul_eq_zero.mp hz).resolve_left h₂
    refine ⟨x0,(double σ c y).mp ⟨?_,?_⟩,z0⟩
    · have w := square σ c x y z
      rw [h,x0,z0] at w
      simpa using w.symm
    · rw [derivative σ c x y z,h,x0,hy,z0]
      ring
  · rintro ⟨x0,ya,z0⟩
    have yn : y ≠ 0 := ya.symm ▸ center_ne σ c
    obtain ⟨e,d⟩ := (double σ c y).mpr ya
    have h : equation σ c x y z = 0 := by
      apply (mul_eq_zero.mp (show y * equation σ c x y z = 0 from ?_)).resolve_left yn
      rw [square,e,x0,z0]
      ring
    refine ⟨h,by rw [x0,mul_zero],?_,by rw [z0,mul_zero]⟩
    rw [derivative σ c x y z,h,x0,z0] at d
    exact (mul_eq_zero.mp (by simpa using d :
      y*(z^2 + (G σ c).derivative.eval y) = 0)).resolve_left yn

theorem geometric_critical (x y z : L) :
    critical σ c x y z ↔ x = 0 ∧ y = σ (A c) ∧ z = -σ (genericP c) / σ (A c) := by
  rw [singular_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  rw [eq_div_iff (center_ne σ c),h,mul_comm z,eq_neg_iff_add_eq_zero]

def residual (y : L) := (y-σ (B c))*(y-σ (D c))*(y-σ (E c))

theorem residual_ne : residual σ c (σ (A c)) ≠ 0 := by
  obtain ⟨ab,ad,ae,_⟩ := roots_distinct c
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (σ.injective.ne ab))
    (sub_ne_zero.mpr (σ.injective.ne ad))) (sub_ne_zero.mpr (σ.injective.ne ae))

theorem centered (x y z : L) :
    y * equation σ c x y z =
      y*x^2 + (y*z+σ (genericP c))^2 + (y - σ (A c))^2 * residual σ c y := by
  rw [square,image_shape,shape_value,residual]
  ring


end HigherReconstruction.D5Contact.Formal.Geometry

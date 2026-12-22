import HigherReconstruction.PeifferNodeDivide

/-! # Unique normal form modulo (w²−uv) and the multiplication law -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Division
open PowerSeries
universe u
variable {D : Type u} [CommRing D] (v : D)

def equation : Ideal (P D) := Ideal.span {relation v}
abbrev Q := P D ⧸ equation v
def π : P D →+* Q v := Ideal.Quotient.mk (equation v)

theorem kills : π v (relation v) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem (I:=equation v)).mpr (Ideal.subset_span (Set.mem_singleton _))

theorem law : π v X * π v X = π v (C (uv v)) := by
  have h := kills v
  rw [relation,map_sub,map_mul] at h
  exact sub_eq_zero.mp h

def coord (x : PowerSeries D) := π v (C x)

def normal (p : PowerSeries D × PowerSeries D) : Q v := π v (form p.1 p.2)

theorem normal_apply (x y : PowerSeries D) :
    normal v (x,y) = coord v x + π v X * coord v y := by
  rw [normal,form,map_add,map_mul,coord,coord]

theorem normal_bijective : Function.Bijective (normal v) := by
  constructor
  · rintro ⟨x,y⟩ ⟨c,d⟩ h
    change π v (form x y) = π v (form c d) at h
    have z : π v (form x y - form c d) = 0 := by rw [map_sub,h,sub_self]
    have g : form x y-form c d ∈ equation v :=
      (Ideal.Quotient.eq_zero_iff_mem (I:=equation v)).mp z
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp g
    have en : q = 0 := rigid v q (fun n => by
      rw [← hq,map_sub,high_form,high_form,sub_self])
    rw [en,mul_zero] at hq
    have he := sub_eq_zero.mp hq
    have i := congrArg (coeff 0) he
    have j := congrArg (coeff 1) he
    rw [zero_form,zero_form] at i
    rw [one_form,one_form] at j
    exact Prod.ext i j
  · intro z
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,y,q,hq⟩ := divide v f
    refine ⟨(x,y),?_⟩
    change π v (form x y) = π v f
    rw [hq,map_add,map_mul,kills,zero_mul,add_zero]

def coords := Equiv.ofBijective (normal v) (normal_bijective v)

theorem normal_add (x y c d : PowerSeries D) :
    normal v (x+c,y+d) = normal v (x,y)+normal v (c,d) := by
  simp only [normal_apply,coord,map_add,mul_add]
  abel

theorem normal_mul (x y c d : PowerSeries D) :
    normal v (x*c+uv v*(y*d),x*d+y*c) = normal v (x,y)*normal v (c,d) := by
  simp only [normal_apply,coord,map_add,map_mul]
  rw [add_mul,mul_add,mul_add,mul_add,mul_mul_mul_comm (π v X) _ (π v X),law,
      mul_left_comm (π v (C x)) (π v X),mul_assoc (π v X) _ (π v (C c))]
  abel

#print axioms normal_bijective
#print axioms normal_mul
end HigherReconstruction.ResidueDual.Node.Division

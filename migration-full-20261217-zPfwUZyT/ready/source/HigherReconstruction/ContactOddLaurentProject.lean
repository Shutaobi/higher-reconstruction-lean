import HigherReconstruction.ContactOddLaurentHom
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The literal even-power projection is an E₀-bimodule map on the
odd Laurent factor. On the odd sector it kills coefficients, and on
the even sector it reindexes q^(2n) to u^n, without a basis choice. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent

open Finsupp
variable {k : Type*} [Field k]
abbrev L (k : Type*) [Field k] := AddMonoidAlgebra k ℤ

def mono (n : ℤ) (x : k) : L k := AddMonoidAlgebra.single n x

def double : L k →ₗ[k] L k := Finsupp.lmapDomain k k (fun p : ℤ => 2*p)

def evenDown : L k →ₗ[k] L k :=
  Finsupp.lsum k (fun p : ℤ => if Even p then Finsupp.lsingle (p/2) else 0)

@[simp] theorem double_mono (n : ℤ) (x : k) :
    double (mono n x) = mono (2*n) x := Finsupp.mapDomain_single

@[simp] theorem evenDown_mono (n : ℤ) (x : k) :
    evenDown (mono n x) = if Even n then mono (n/2) x else 0 := by
  let M : ℤ → k →ₗ[k] (ℤ →₀ k) := fun p =>
    if Even p then Finsupp.lsingle (p/2) else 0
  have h := Finsupp.lsum_single k M n x
  rw [show evenDown (mono n x) = Finsupp.lsum k M (Finsupp.single n x) by rfl, h]
  by_cases p : Even n <;> simp [M,p,mono]

@[simp] theorem evenDown_double (x : L k) : evenDown (double x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single n c =>
    change evenDown (double (mono n c)) = _
    rw [double_mono,evenDown_mono,if_pos]
    · congr 1
      omega
    · exact ⟨n,by ring⟩

private theorem even_add_double (a b : ℤ) : Even (2*a+b) ↔ Even b := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c-a,by omega⟩
  · rintro ⟨c,hc⟩
    exact ⟨c+a,by omega⟩

theorem evenDown_left (x y : L k) :
    evenDown (double x * y) = x * evenDown y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp [add_mul,hx,hz]
  | single a u =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp [mul_add,hy,hz]
    | single b v =>
      change evenDown (double (mono a u) * mono b v) = mono a u * evenDown (mono b v)
      rw [double_mono,show mono (2*a) u * mono b v = mono (2*a+b) (u*v) from AddMonoidAlgebra.single_mul_single ..,
        evenDown_mono, evenDown_mono]
      by_cases h : Even b
      · rw [if_pos ((even_add_double a b).mpr h), if_pos h]
        rw [show mono a u * mono (b/2) v = mono (a+b/2) (u*v) from AddMonoidAlgebra.single_mul_single ..]
        congr 1
        omega
      · simp [h,even_add_double]

theorem evenDown_right (x y : L k) :
    evenDown (x * double y) = evenDown x * y := by
  rw [mul_comm x,evenDown_left,mul_comm y]

theorem double_mul (x y : L k) :
    double (x*y) = double x * double y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp [add_mul,hx,hz]
  | single a u =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp [mul_add,hy,hz]
    | single b v =>
      change double (mono a u * mono b v) = double (mono a u) * double (mono b v)
      simp only [mono,AddMonoidAlgebra.single_mul_single]
      change double (mono (a+b) (u*v)) = double (mono a u) * double (mono b v)
      rw [double_mono,double_mono,double_mono,
        show mono (2*a) u * mono (2*b) v = mono (2*a+2*b) (u*v) from AddMonoidAlgebra.single_mul_single ..]
      congr 1
      ring

#print axioms evenDown_double
#print axioms evenDown_left
#print axioms evenDown_right
#print axioms double_mul
end HigherReconstruction.ContactFormal.OddLaurent

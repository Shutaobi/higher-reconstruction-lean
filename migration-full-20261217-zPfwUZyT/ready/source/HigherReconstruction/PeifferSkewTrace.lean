import HigherReconstruction.PeifferSkewRestriction

/-! # Explicit averaging of an underlying projective splitting
Neither the coefficient subring nor the involution is central.
The scalar used for division by two is independently central. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A B X Y : Type u} [Ring A] [Ring B]
  [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]

structure SplitTwo (j : A →+* B) where
  z : B
  square : z*z = 1
  twist : ∀ a, ∃ b, z*j a = j b*z
  pair : Function.Bijective fun p : A × A => j p.1 + j p.2*z
  half : B
  commute : ∀ b, half*b = b*half
  sum : half+half = 1

namespace SplitTwo
open Restriction
variable {j : A →+* B} (t : SplitTwo j)

include t in
theorem free : Free j := by
  letI := scalars j B
  let f : (A × A) →ₗ[A] B := {
    toFun p := j p.1 + j p.2 * t.z
    map_add' := by
      rintro ⟨a,b⟩ ⟨c,d⟩
      change j (a+c)+j (b+d)*t.z = j a+j b*t.z+(j c+j d*t.z)
      rw [map_add,map_add,add_mul,add_add_add_comm (j a)]
    map_smul' := by
      rintro c ⟨a,b⟩
      change j (c*a)+j (c*b)*t.z = j c*(j a+j b*t.z)
      rw [map_mul,map_mul,mul_add,mul_assoc] }
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f t.pair)

variable (g : X →+ Y) (linear : ∀ a x, g (j a • x) = j a • g x)
def trace : X →+ Y where
  toFun x := g x + t.z • g (t.z • x)
  map_zero' := by simp
  map_add' x y := by rw [map_add,smul_add,map_add,smul_add,add_add_add_comm]

theorem trace_z (x : X) :
    t.trace g (t.z • x) = t.z • t.trace g x := by
  change g (t.z • x)+t.z • g (t.z • t.z • x) =
    t.z • (g x + t.z • g (t.z • x))
  rw [← mul_smul,t.square,one_smul,smul_add,← mul_smul,t.square,one_smul,add_comm]

include linear in
theorem trace_j (a : A) (x : X) :
    t.trace g (j a • x) = j a • t.trace g x := by
  obtain ⟨b,h⟩ := t.twist a
  have h' : t.z*j b = j a*t.z := by
    calc
      _ = (t.z*(j b*t.z))*t.z := by rw [mul_assoc t.z _ t.z,mul_assoc (j b),t.square,mul_one]
      _ = _ := by rw [← h,← mul_assoc,t.square,one_mul]
  change g (j a • x)+t.z • g (t.z • j a • x) =
    j a • (g x + t.z • g (t.z • x))
  rw [linear,← mul_smul,h,mul_smul,linear,← mul_smul,h',mul_smul,smul_add]

include linear in
theorem trace_lin (b : B) (x : X) :
    t.trace g (b • x) = b • t.trace g x := by
  obtain ⟨⟨a,c⟩,h⟩ := t.pair.surjective b
  change j a + j c*t.z = b at h
  rw [← h,add_smul,add_smul,mul_smul,mul_smul,map_add,
    t.trace_j g linear,t.trace_j g linear,trace_z]

def average : X →ₗ[B] Y where
  toFun x := t.half • t.trace g x
  map_add' x y := by rw [map_add,smul_add]
  map_smul' b x := by
    change t.half • t.trace g (b • x) = b • t.half • t.trace g x
    rw [t.trace_lin g linear,← mul_smul,t.commute,mul_smul]

#print axioms free
#print axioms trace_lin
#print axioms average
end SplitTwo
end HigherReconstruction.FiniteQuotient


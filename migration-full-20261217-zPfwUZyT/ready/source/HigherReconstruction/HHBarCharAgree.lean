import HigherReconstruction.HHBarCharAxes

/-! Comparing linear expressions after substituting a normal line in
every scalar coefficient, without choosing a matrix basis for each module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open CompletedDiagonalOperators

variable {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {φ : R →+* R}

def Agree (φ : R →+* R) (x y : M) : Prop :=
  ∀ p : Module.Dual R M, φ (p x) = φ (p y)

namespace Agree

variable {a b c d : M}

@[refl] theorem refl (φ : R →+* R) (a : M) : Agree φ a a := fun _ => rfl

theorem symm (h : Agree φ a b) : Agree φ b a := fun p => (h p).symm

theorem trans (h : Agree φ a b) (q : Agree φ b c) : Agree φ a c :=
  fun p => (h p).trans (q p)

theorem add (h : Agree φ a b) (q : Agree φ c d) : Agree φ (a+c) (b+d) := by
  intro p
  rw [map_add,map_add,map_add,map_add,h p,q p]

theorem neg (h : Agree φ a b) : Agree φ (-a) (-b) := by
  intro p
  rw [map_neg,map_neg,map_neg,map_neg,h p]

theorem sub (h : Agree φ a b) (q : Agree φ c d) : Agree φ (a-c) (b-d) := by
  intro p
  rw [map_sub,map_sub,map_sub,map_sub,h p,q p]

theorem smul (h : Agree φ a b) (r : R) : Agree φ (r • a) (r • b) := by
  intro p
  rw [map_smul p,map_smul p,smul_eq_mul,smul_eq_mul,map_mul,map_mul,h p]

theorem zero_scalar {r : R} (h : φ r = 0) (a : M) : Agree φ (r • a) 0 := by
  intro p
  rw [map_smul,smul_eq_mul,map_mul,h,zero_mul,map_zero,map_zero]

theorem post (h : Agree φ a b) (f : M →ₗ[R] N) : Agree φ (f a) (f b) :=
  fun p => h (p.comp f)

theorem mul_left (x : Module.End R M) {y z : Module.End R M} (h : Agree φ y z) :
    Agree φ (x*y) (x*z) := h.post (LinearMap.mul R _ x)

theorem mul_right (x : Module.End R M) {y z : Module.End R M} (h : Agree φ y z) :
    Agree φ (y*x) (z*x) := h.post ((LinearMap.mul R _).flip x)

theorem pi [Fintype I] [DecidableEq I] (x y : I → R) (h : ∀ i, φ (x i) = φ (y i)) :
    Agree φ x y := by
  intro p
  have ev (v : I → R) : φ (p v) = ∑ i, φ (v i) * φ (p (Pi.single i 1)) := by
    have hv : (∑ i, v i • (Pi.single i 1 : I → R)) = v := by
      funext a
      rw [Finset.sum_apply,Finset.sum_eq_single a]
      · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      · intro i _ hi; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
      · simp
    conv_lhs => rw [←hv,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,map_mul]
  rw [ev,ev y]
  simp only [h]

theorem factor {a b : Module.Dual R M} {v : M} (h : Agree φ a b) (q : Agree φ v 0) :
    Agree φ (factorization a v) (contract b) := by
  have e := (h.post (contract (R:=R) (V:=M))).add (q.post (wedge (R:=R) (V:=M)))
  rw [map_zero,add_zero] at e
  exact e

theorem row [Fintype I] (x y : I → R) (h : ∀ i, φ (x i) = φ (y i)) :
    Agree φ (∑ i, x i • (LinearMap.proj i : Module.Dual R (I → R)))
      (∑ i, y i • (LinearMap.proj i : Module.Dual R (I → R))) := by
  intro p
  rw [map_sum,map_sum,map_sum,map_sum]
  simp only [map_smul p,smul_eq_mul,map_mul,h]

theorem zero_row [Fintype I] (x : I → R) (h : ∀ i, φ (x i) = 0) :
    Agree φ (∑ i, x i • (LinearMap.proj i : Module.Dual R (I → R))) 0 := by
  intro p
  rw [map_sum,map_sum,map_zero,map_zero]
  simp only [map_smul p,smul_eq_mul,map_mul,h,zero_mul,Finset.sum_const_zero]

theorem one_row [Fintype I] [DecidableEq I] (x : I → R) (j : I) (r : R)
    (h : ∀ i, φ (x i) = if j = i then φ r else 0) :
    Agree φ (∑ i, x i • (LinearMap.proj i : Module.Dual R (I → R)))
      (r • (LinearMap.proj j : Module.Dual R (I → R))) := by
  intro p
  rw [map_sum,map_sum]
  simp only [map_smul p,smul_eq_mul,map_mul,h,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

end Agree
#print axioms Agree.factor
#print axioms Agree.pi
end HigherReconstruction.Characteristic.K

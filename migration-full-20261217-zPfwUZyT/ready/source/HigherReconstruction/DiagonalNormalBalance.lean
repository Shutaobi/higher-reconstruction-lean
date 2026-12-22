import HigherReconstruction.DiagonalNormalHom
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

variable (σ : A →ₐ[k] A) (v : Option I → A)
   {W : Type} [AddCommGroup W] [Module k W]

def Balanced (f : A →ₗ[k] A →ₗ[k] W) (x : A) : Prop :=
  ∀ a b, f (a*x) b = f a (x*b)

namespace Balanced
variable {f : A →ₗ[k] A →ₗ[k] W} {x y : A}

theorem one : Balanced f 1 := fun a b => by rw [mul_one,one_mul]
theorem zero : Balanced f 0 := fun a b => by rw [mul_zero,zero_mul,map_zero,LinearMap.zero_apply,map_zero]
theorem add (hx : Balanced f x) (hy : Balanced f y) : Balanced f (x+y) := by
  intro a b
  rw [mul_add,add_mul,map_add,LinearMap.add_apply,hx a b,hy a b,map_add]
theorem mul (hx : Balanced f x) (hy : Balanced f y) : Balanced f (x*y) := by
  intro a b;rw [← mul_assoc,hy _ _,hx _ _,mul_assoc]
theorem smul (t : k) (hx : Balanced f x) : Balanced f (t • x) := by
  intro a b
  rw [mul_smul_comm,smul_mul_assoc,map_smul,LinearMap.smul_apply,hx _ _,map_smul]
theorem inverse (hx : Balanced f x) (e : y*x=1) (g : x*y=1) : Balanced f y := by
  intro a b
  have h := hx (a*y) (y*b)
  rwa [mul_assoc a,e,mul_one,← mul_assoc x,g,one_mul,eq_comm] at h
end Balanced

def balanceMap : A →ₗ[k] A →ₗ[k] (Space k A I 0 ⧸ LinearMap.range (D σ v 0)) :=
  TensorProduct.curry ((LinearMap.range (D σ v 0)).mkQ.comp (unitAt (Cell.blank I)))

theorem balanceMap_apply (a b : A) : balanceMap σ v a b =
    (LinearMap.range (D σ v 0)).mkQ (single (Cell.blank I) a b) := rfl

def basic (c : Option I) : Cell I 1 := (Cell.blank I).bump c (by intro;rfl)
theorem first_boundary (c : Option I) (a b : A) :
    D σ v 0 (single (basic c) a b) =
      single (Cell.blank I) (σ a*v c) b - single (Cell.blank I) (σ a) (v c*b) := by
  rw [← unit_single,on_diff,sum_eq_single c]
  · have h : 0 < (basic c).count c := Cell.bump_pos _ _ _
    have g : τ (k:=k) (basic c) c = 1 := by
      rw [τ,basic,Cell.bump_count]
      cases c <;> simp [Cell.blank,Cell.count,parity]
    rw [lower_apply _ _ _ _ h,Cell.blank_eq ((basic c).prune c h),g,one_smul]
  · intro d _ e
    exact on_none σ v _ _ (by
      rw [basic,Cell.bump_count,if_neg e,add_zero];exact Nat.lt_irrefl 0) _
  · exact fun h => False.elim (h (mem_univ _))

theorem balance_gen (inv : ∀ a, σ (σ a) = a) (c : Option I) :
    Balanced (balanceMap σ v) (v c) := by
  intro a b
  rw [balanceMap_apply,balanceMap_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨single (basic c) (σ a) b,by rw [first_boundary,inv]⟩

theorem balance_kernel (gen : ∀ x, Balanced (balanceMap σ v) x)
    (z : Space k A I 0) (hz : mult 0 z = 0) : ∃ w, D σ v 0 w = z := by
  let Q := (LinearMap.range (D σ v 0)).mkQ
  have eq : Q = ((balanceMap σ v).flip 1).comp (mult 0) := by
    refine space_ext fun m a b => ?_
    rw [Cell.blank_eq m,LinearMap.comp_apply,mult_apply,LinearMap.flip_apply,
      gen _ a 1,mul_one,balanceMap_apply]
  have h : Q z = 0 := by rw [eq,LinearMap.comp_apply,hz,map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp h

#print axioms first_boundary
#print axioms balance_gen
#print axioms balance_kernel
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution

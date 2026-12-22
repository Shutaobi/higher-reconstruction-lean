import HigherReconstruction.PeifferOrdinaryDelta

/-! # Normalization and multilinearity in a variable slot -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

structure Normal (k : Type*) [Field k] {A M : Type*} [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] (f : List A → M) : Prop where
  add : ∀ u v x y, f (u ++ (x+y)::v) = f (u ++ x::v) + f (u ++ y::v)
  smul : ∀ u v (r : k) x, f (u ++ (r • x)::v) = r • f (u ++ x::v)
  one : ∀ u v, f (u ++ 1::v) = 0

variable (a : Actions k C A M) {f : List A → M} (hf : Normal k f)

theorem Normal.head (h : Normal k f) (x : A) : Normal k (fun l => f (x::l)) :=
  ⟨fun p => h.add (x::p),fun p => h.smul (x::p),fun p => h.one (x::p)⟩

theorem rest_zero (x : A) (l : List A) : rest a 0 x l = 0 := by
  induction l generalizing x with
  | nil => simp [rest]
  | cons y l ih =>
    change (0:M) - rest a 0 y l = 0
    rw [ih,sub_self]

include hf

theorem rest_add (x y : A) (l : List A) :
    rest a f (x+y) l = rest a f x l + rest a f y l := by
  cases l with
  | nil => simp [rest]
  | cons z l =>
    have head : (fun w => f ((x+y)::w)) = fun w => f (x::w) + f (y::w) :=
      funext (fun w => hf.add [] w x y)
    have split (g h : List A → M) :
        rest a (fun w => g w + h w) z l = rest a g z l + rest a h z l := by
      have e := rest_sub a (g+h) h z l
      change rest a (g+h-h) z l = _ at e
      rw [add_sub_cancel_right] at e
      exact sub_eq_iff_eq_add.mp e.symm
    have start : f ((x*z+y*z)::l) = f (x*z::l) + f (y*z::l) := hf.add [] l _ _
    simp only [rest,add_mul,start,head]
    rw [split (fun w => f (x::w)) (fun w => f (y::w))]
    abel

omit hf in
theorem rest_scalar (g : List A → M) (x : A) (l : List A) (c : k) :
    rest a (fun w => c • g w) x l = c • rest a g x l := by
  induction l generalizing g x with
  | nil => simp only [rest,map_smul,LinearMap.smul_apply]
  | cons y l ih =>
    simp only [rest,smul_sub]
    rw [ih (fun w => g (x::w)) y]

theorem rest_smul (c : k) (x : A) (l : List A) :
    rest a f (c • x) l = c • rest a f x l := by
  cases l with
  | nil => simp [rest]
  | cons z l =>
    have head : (fun w => f ((c • x)::w)) = fun w => c • f (x::w) :=
      funext (fun w => hf.smul [] w c x)
    have start : f ((c • (x*z))::l) = c • f (x*z::l) := hf.smul [] l _ _
    simp only [rest,smul_mul_assoc,start,head,smul_sub]
    rw [rest_scalar a (fun w => f (x::w))]

theorem rest_one (l : List A) : rest a f 1 l = f l := by
  cases l with
  | nil => exact a.R_one _
  | cons z l =>
    have head : (fun w => f (1::w)) = 0 := funext (fun w => hf.one [] w)
    rw [rest,one_mul,head,rest_zero,sub_zero]

#print axioms rest_add
#print axioms rest_smul
#print axioms rest_one
end Ordinary
end HigherReconstruction.FixedPhi


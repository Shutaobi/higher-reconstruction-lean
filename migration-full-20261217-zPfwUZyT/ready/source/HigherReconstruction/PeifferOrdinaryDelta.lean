import HigherReconstruction.FixedPhi

/-! # Ordinary ungraded Hochschild differential in all arities

A cochain of pure arity is extended by zero to lists of other
lengths. `rest f a` is the signed sum beginning at the first adjacent
multiplication and ending with the right action; the full coboundary is
the left action minus this sum. No finiteness on A or M is used. -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable (a : Actions k C A M)

def rest (f : List A → M) (x : A) : List A → M
  | [] => a.R (f []) x
  | y::l => f (x*y::l) - rest (fun w => f (x::w)) y l

def delta (f : List A → M) : List A → M
  | [] => 0
  | x::l => a.L x (f l) - rest a f x l

theorem rest_sub (f g : List A → M) (x : A) (l : List A) :
    rest a (fun w => f w - g w) x l = rest a f x l - rest a g x l := by
  induction l generalizing f g x with
  | nil => simp only [rest,map_sub,LinearMap.sub_apply]
  | cons y l ih =>
    simp only [rest]
    rw [ih (fun w => f (x::w)) (fun w => g (x::w)) y]
    abel

theorem rest_left (f : List A → M) (x y : A) (l : List A) :
    rest a (fun w => a.L x (f w)) y l = a.L x (rest a f y l) := by
  induction l generalizing f y with
  | nil => exact (a.LR x (f []) y).symm
  | cons z l ih =>
    simp only [rest,map_sub]
    rw [ih (fun w => f (y::w)) z]

theorem rest_rest (f : List A → M) (x y : A) (l : List A) :
    rest a (rest a f x) y l = rest a f (x*y) l := by
  induction l generalizing f x y with
  | nil => exact (a.R_mul (f []) x y).symm
  | cons z l ih =>
    simp only [rest,mul_assoc]
    rw [rest_sub a (fun w => f (x*y::w)) (rest a (fun w => f (x::w)) y) z l,
      ih (fun w => f (x::w)) y z]
    abel

theorem square (f : List A → M) : delta a (delta a f) = 0 := by
  funext w
  match w with
  | [] => rfl
  | [x] => simp [delta,rest]
  | x::y::l =>
    simp only [delta,rest,Pi.zero_apply,map_sub,a.L_mul]
    rw [rest_sub a (fun w => a.L x (f w)) (rest a f x) y l, rest_left, rest_rest]
    abel

theorem rest_scale (f : List A → M) (x : A) (l : List A) (c : C) :
    rest a (fun w => c • f w) x l = c • rest a f x l := by
  induction l generalizing f x with
  | nil => exact a.R_c c (f []) x
  | cons y l ih =>
    simp only [rest,smul_sub]
    rw [ih (fun w => f (x::w)) y]

theorem delta_sub (f g : List A → M) :
    delta a (f-g) = delta a f - delta a g := by
  funext w
  cases w with
  | nil => simp [delta]
  | cons x l =>
    simp only [delta,Pi.sub_apply,map_sub]
    rw [show f-g = (fun w => f w - g w) from rfl,rest_sub]
    abel

def d : Module.End C (List A → M) where
  toFun := delta a
  map_add' f g := by
    have h := delta_sub a (f+g) g
    rw [add_sub_cancel_right] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  map_smul' c f := by
    funext w
    cases w with
    | nil => simp [delta]
    | cons x l =>
      change a.L x (c • f l) - rest a (fun w => c • f w) x l =
        c • (a.L x (f l) - rest a f x l)
      rw [a.L_c,rest_scale,smul_sub]

#print axioms square
#print axioms d
end Ordinary
end HigherReconstruction.FixedPhi


import HigherReconstruction.XZBarCoderiv

/-!
# End terms of the cup-product chain equation

The right outer action is signed.  Its sign is exactly the one that
moves the end of a prefix to the beginning of its adjacent suffix.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def fv (f : Functional k) (w : List ℤ) := applyOuter 0 f (first w)
def rv (f : Functional k) (w : List ℤ) := applyOuter 0 f (last w)
def LF (f g : Functional k) (x y : List ℤ) :=
  mu k (deg x+1) (deg y) * fv f x * g (atom y)
def LR (f g : Functional k) (x y : List ℤ) :=
  mu k (deg x+1) (deg y) * rv f x * g (atom y)
def RF (f g : Functional k) (x y : List ℤ) :=
  sgn k (deg x) * (mu k (deg x) (deg y+1) * f (atom x) * fv g y)
def RR (f g : Functional k) (x y : List ℤ) :=
  sgn k (deg x) * (mu k (deg x) (deg y+1) * f (atom x) * rv g y)

theorem fv_head (f : Functional k) (a : ℤ) (w : List ℤ) :
    fv f (a::w) = mu k a (deg w) * f (atom w) := by
  rw [fv,first_formula,graded_coeff]

theorem rv_tail (f : Functional k) (a : ℤ) (w : List ℤ) :
    rv f (w++[a]) = sgn k ((a-1)*deg w) * (mu k a (deg w) * f (atom w)) := by
  rw [rv,last_formula,graded_coeff]

theorem across_scalar (a i j : ℤ) :
    mu k (i+a) j * sgn k ((a-1)*i) * mu k a i = sgn k i * mu k i (a+j) * mu k a j := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> by_cases ha : a%2=0 <;>
    simp [sgn,mul_even,prev,mu,gradedMul,sum_parity,hi,hj,ha]

theorem across (f g : Functional k) (x : List ℤ) (a : ℤ) (y : List ℤ) :
    LR f g (x++[a]) y = RF f g x (a::y) := by
  rw [LR,RF,rv_tail,fv_head,deg_tail,deg_head,
    show deg x+(a-1)+1=deg x+a by omega,show a-1+deg y+1=a+deg y by omega]
  linear_combination f (atom x) * g (atom y) * across_scalar (k := k) a (deg x) (deg y)

theorem middle_cancel (f g : Functional k) (w : List ℤ) :
    sumAt (LR f g) w = sumAt (RF f g) w := by
  simpa [LR,RF,fv,rv,last,first] using telescope (LR f g) (RF f g) (across f g) w

theorem left_sum (f g : Functional k) (w : List ℤ) :
    sumAt (LF f g) w = fv (barCup f g) w := by
  cases w with
  | nil => simp [sum_nil,LF,fv,first]
  | cons a w =>
    have hz : LF f g [] (a::w)=0 := by simp [LF,fv,first]
    rw [sum_head,hz,zero_add,fv_head,cup_sum,← sum_mul]
    apply sum_ext;intro x y h;subst w
    rw [LF,pureWeight,fv_head,deg_head,deg_append,
      show a-1+deg x+1=a+deg x by omega]
    linear_combination -(f (atom x) * g (atom y)) * mu_assoc (k := k) a (deg x) (deg y)

theorem right_scalar (a i j : ℤ) :
    sgn k i * mu k i (j+a) * sgn k ((a-1)*j) * mu k a j =
      sgn k ((a-1)*(i+j)) * mu k a (i+j) * mu k i j := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> by_cases ha : a%2=0 <;>
    simp [sgn,mul_even,prev,mu,gradedMul,sum_parity,hi,hj,ha]

theorem right_sum (f g : Functional k) (w : List ℤ) :
    sumAt (RR f g) w = rv (barCup f g) w := by
  induction w using List.reverseRecOn with
  | nil => simp [sum_nil,RR,rv,last]
  | append_singleton w a =>
    have hz : RR f g (w++[a]) []=0 := by simp [RR,rv,last]
    rw [sum_tail,hz,zero_add,rv_tail,cup_sum,← mul_assoc,← sum_mul]
    apply sum_ext;intro x y h;subst w
    rw [RR,pureWeight,rv_tail,deg_tail,deg_append,
      show deg y+(a-1)+1=deg y+a by omega]
    linear_combination f (atom x) * g (atom y) * right_scalar (k := k) a (deg x) (deg y)

theorem inside_weight_cycles {f g : Functional k} (hf : barD 0 f=0) (hg : barD 0 g=0)
    (x y : List ℤ) :
    Iweight f g x y = (LR f g x y - LF f g x y) + (RR f g x y - RF f g x y) := by
  have hx := eval_cycle hf (unitCell x)
  have hy := eval_cycle hg (unitCell y)
  rw [diff_cell,cocycle_formula] at hx hy
  have hfx : f (inside x) = rv f x - fv f x := by
    rw [fv,rv,← neg_sub];exact eq_neg_of_add_eq_zero_right hx
  have hgy : g (inside y) = rv g y - fv g y := by
    rw [fv,rv,← neg_sub];exact eq_neg_of_add_eq_zero_right hy
  rw [Iweight,hfx,hgy,LR,LF,RR,RF];ring

theorem cup_closed {f g : Functional k} (hf : barD 0 f=0) (hg : barD 0 g=0) :
    barD 0 (barCup f g)=0 := by
  apply cycle_barD_zero
  intro w
  have hi : Iweight f g = fun x y =>
      (LR f g x y-LF f g x y)+(RR f g x y-RF f g x y) :=
    funext fun x => funext fun y => inside_weight_cycles hf hg x y
  rw [cocycle_formula,cup_inside,hi,sum_add,sum_sub,sum_sub,middle_cancel,left_sum,right_sum]
  unfold rv fv;abel

#print axioms middle_cancel
#print axioms cup_closed
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse

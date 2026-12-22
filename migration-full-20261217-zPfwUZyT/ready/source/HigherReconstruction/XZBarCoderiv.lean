import HigherReconstruction.XZBarCuts

/-!
# Internal bar differential as a coderivation

Only adjacent-letter merges occur.  The merge into a scalar word is
omitted in both sides of the normalized tensor identity.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

@[elab_as_elim] theorem induction_double {motive : Double k → Prop} (v : Double k)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : k) x, motive x → motive (a • x))
    (base : ∀ x y, motive (tensorCell x y)) : motive v := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single p c =>
    rcases p with ⟨x,y⟩
    simpa [tensorCell,smul_single] using smul c _ (base x y)

def tensorI : Double k →ₗ[k] Double k := linearCombination k fun uv =>
    putRight uv.2 (inside uv.1) + sgn k (deg uv.1) • putLeft uv.1 (inside uv.2)

def headMerge (a : ℤ) : List ℤ → BW k
  | [] => 0
  | b::w => merge a b w

def mergeL (a : ℤ) : Double k →ₗ[k] Double k := linearCombination k fun uv =>
  putRight uv.2 (headMerge a uv.1)

theorem I_head (a : ℤ) (w : List ℤ) :
    inside (k := k) (a::w) = sgn k (a-1) • (headMerge a w + pref a (inside w)) := by
  cases w with
  | nil => simp [inside,headMerge]
  | cons b w => rfl

theorem tensorI_cell (x y : List ℤ) :
    tensorI (tensorCell (k := k) x y) =
      putRight y (inside x) + sgn k (deg x) • putLeft x (inside y) := by
  simp [tensorI,tensorCell]

theorem mergeL_cell (a : ℤ) (x y : List ℤ) :
    mergeL a (tensorCell (k := k) x y) = putRight y (headMerge a x) := by
  simp [mergeL,tensorCell]

theorem tensorI_push (a : ℤ) (v : Double k) :
    tensorI (push a v) = sgn k (a-1) • (mergeL a v + push a (tensorI v)) := by
  induction v using induction_double with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy,smul_add];abel
  | smul c _ hx => simp only [map_smul,hx,← smul_add];rw [smul_comm]
  | base x y =>
    rw [push_cell,tensorI_cell,I_head,map_smul,map_add,mergeL_cell,tensorI_cell,
      map_add,push_right,map_smul,push_left,deg_head,sgn_sum,mul_smul,smul_add,smul_add,smul_add]
    abel

theorem merge_push (a b : ℤ) (v : Double k) :
    mergeL a (push b v) =
      if a+b=0 then 0 else mu k a b • push (a+b) v := by
  induction v using induction_double with
  | zero => simp
  | add _ _ hx hy => by_cases h : a+b=0 <;> simp [hx,hy,h,smul_add]
  | smul c _ hx =>
    by_cases h : a+b=0
    · simp [hx,h]
    · simp only [map_smul,hx,if_neg h];rw [smul_comm]
  | base x y =>
    by_cases h : a+b=0 <;> simp [mergeL_cell,headMerge,merge,h,mu]

theorem merge_diagonal (a : ℤ) (w : List ℤ) :
    diagonal (headMerge (k := k) a w) =
      putLeft [] (headMerge a w) + mergeL a (cuts w) := by
  cases w with
  | nil => simp [headMerge,cuts,mergeL_cell]
  | cons b w =>
    rw [cuts,map_add,mergeL_cell,merge_push]
    by_cases h : a+b=0 <;> simp [headMerge,merge,h,mu,cuts,smul_add]

theorem inside_diagonal (w : List ℤ) :
    diagonal (inside (k := k) w) = tensorI (cuts w) := by
  induction w with
  | nil => simp [inside,cuts,tensorI_cell]
  | cons a w ih =>
    rw [I_head,map_smul,map_add,merge_diagonal,diagonal_pref,ih,
      cuts,map_add,tensorI_cell,tensorI_push,I_head]
    simp only [inside,map_zero,zero_add,show deg []=0 by rfl,zero_sgn,one_smul,
      map_smul,map_add,smul_add]
    abel

theorem tensor_left (f g : Functional k) {v : BW k} {i : ℤ} (hv : Gr deg i v) (y : List ℤ) :
    pairWord f g (putRight y v) = mu k i (deg y) * f v * g (atom y) := by
  induction hv with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy,mul_add,add_mul]
  | smul c _ hx => rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul];ring
  | basis x h =>
    change pairWord f g (putRight y (atom x)) = _
    rw [putRight_atom,pair_cell,← h]; simp [mu,gradedMul,atom]

theorem tensor_right (f g : Functional k) (x : List ℤ) {v : BW k} {i : ℤ} (hv : Gr deg i v) :
    pairWord f g (putLeft x v) = mu k (deg x) i * f (atom x) * g v := by
  induction hv with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy,mul_add]
  | smul c _ hx => rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul];ring
  | basis y h =>
    change pairWord f g (putLeft x (atom y)) = _
    rw [putLeft_atom,pair_cell,← h]; simp [mu,gradedMul,atom]

def Iweight (f g : Functional k) (x y : List ℤ) : k :=
  mu k (deg x + 1) (deg y) * f (inside x) * g (atom y) +
  sgn k (deg x) * (mu k (deg x) (deg y+1) * f (atom x) * g (inside y))

theorem cup_inside (f g : Functional k) (w : List ℤ) :
    barCup f g (inside w) = sumAt (Iweight f g) w := by
  rw [barCup,LinearMap.comp_apply,inside_diagonal,sumAt]
  generalize cuts (k := k) w = v
  induction v using induction_double with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul c _ hx => simp only [map_smul,hx]
  | base x y =>
    rw [tensorI_cell,map_add,map_smul,smul_eq_mul,tensor_left _ _ (gr_inside _),
      tensor_right _ _ _ (gr_inside _)]
    simp [tensorCell,Iweight]

#print axioms inside_diagonal
#print axioms cup_inside
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse

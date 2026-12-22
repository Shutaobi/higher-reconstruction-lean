import HigherReconstruction.XZModelLink

/-!
# Suspended shuffle into the normalized bar: actual free-cell chain equations

A nonzero integer d labels the basis u^⌊d/2⌋ e^(d mod 2) of A^d
modulo the scalar unit. A suspended bar letter has degree d−1.
We store unmerged words as lists, and the two outer factors in the
separate coordinates (left degree, word, right degree), using the
graded enveloping convention. Products that hit a scalar unit are
deleted in the normalized internal differential.

p_n maps to [e|…|e]. The odd Laurent cell ηp_n maps to the sum of
all insertions of u. Internal contributions from eu and ue cancel at
the level of actual words, and the two ends yield the differences
e_L−e_R and u_L−u_R. These formulas are on the comparison generators,
not a claim of a full general-purpose bar library.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

abbrev BW (k : Type u) [Zero k] := List ℤ →₀ k
abbrev Outer (k : Type u) [Zero k] := (ℤ × List ℤ × ℤ) →₀ k

def run (n : ℕ) : List ℤ := List.replicate n 1
def ins (i j : ℕ) : List ℤ := run i ++ 2 :: run j
def glued (i j : ℕ) : List ℤ := run i ++ 3 :: run j
@[simp] theorem run_zero : run 0 = [] := rfl
theorem run_front (i : ℕ) : run (i+1) = 1 :: run i := List.replicate_succ
theorem run_back (i : ℕ) : run (i+1) = run i ++ [1] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    calc
      run (i+1+1) = 1 :: run (i+1) := run_front _
      _ = 1 :: (run i ++ [1]) := congrArg (List.cons 1) ih
      _ = run (i+1) ++ [1] := by rw [run_front]; rfl

theorem ins_front (i j : ℕ) : ins (i+1) j = 1 :: ins i j := by simp [ins,run_front]
theorem ins_back (i j : ℕ) : ins i (j+1) = ins i j ++ [1] := by simp [ins,run_back]
theorem glued_front (i j : ℕ) : glued (i+1) j = 1 :: glued i j := by simp [glued,run_front]

def deg (w : List ℤ) : ℤ := (w.map fun d => d-1).sum

theorem run_deg (n : ℕ) : deg (run n) = 0 := by simp [deg,run]
theorem ins_deg (i j : ℕ) : deg (ins i j) = 1 := by simp [deg,ins,run]
theorem normalized (i j : ℕ) : 0 ∉ run i ∧ 0 ∉ ins i j ∧ 0 ∉ glued i j := by
  simp [ins,glued,run]

def atom (w : List ℤ) : BW k := single w 1
def pref (a : ℤ) : BW k →ₗ[k] BW k := lmapDomain k k (List.cons a)
@[simp] theorem pref_atom (a : ℤ) (w : List ℤ) :
    pref a (atom (k := k) w) = atom (a::w) := Finsupp.mapDomain_single

def p (n : ℕ) : BW k := atom (run n)
def h (n : ℕ) : BW k := ∑ ij ∈ Finset.antidiagonal n, atom (ins ij.1 ij.2)
@[simp] theorem h_zero : h (k := k) 0 = atom [2] := by simp [h,ins]
theorem p_step (n : ℕ) : p (k := k) (n+1) = pref 1 (p n) := by simp [p,run_front]
theorem h_step (n : ℕ) : h (k := k) (n+1) = pref 2 (p (n+1)) + pref 1 (h n) := by
  rw [h,Finset.Nat.sum_antidiagonal_succ]
  simp [p,h,map_sum,ins_front,show ins 0 (n+1) = 2 :: run (n+1) by rfl]

def left (a : ℤ) : BW k →ₗ[k] Outer k := lmapDomain k k (fun w => (a,w,0))
def right (a : ℤ) : BW k →ₗ[k] Outer k := lmapDomain k k (fun w => (0,w,a))
def inner : BW k →ₗ[k] Outer k := lmapDomain k k (fun w => (0,w,0))

def merge (a b : ℤ) (w : List ℤ) : BW k :=
  if a+b=0 then 0 else gradedMul a b (1 : k) 1 • atom ((a+b)::w)

def inside : List ℤ → BW k
  | [] => 0
  | [_] => 0
  | a::b::w => sgn k (a-1) • (merge a b w + pref a (inside (b::w)))

def first : List ℤ → Outer k
  | [] => 0
  | a::w => left a (atom w)

def last (w : List ℤ) : Outer k :=
  match w.reverse with
  | [] => 0
  | a::v => sgn k ((a-1)*deg v.reverse) • right a (atom v.reverse)

def I : BW k →ₗ[k] BW k := linearCombination k inside
def F : BW k →ₗ[k] Outer k := linearCombination k first
def R : BW k →ₗ[k] Outer k := linearCombination k last

def dBar : BW k →ₗ[k] Outer k := F - R + inner.comp I

theorem dBar_apply (w : BW k) : dBar w = F w - R w + inner (I w) := rfl

@[simp] theorem I_atom (w : List ℤ) : I (atom (k := k) w) = inside w := by
  simp [I,atom]
@[simp] theorem F_atom (w : List ℤ) : F (atom (k := k) w) = first w := by
  simp [F,atom]
@[simp] theorem R_atom (w : List ℤ) : R (atom (k := k) w) = last w := by
  simp [R,atom]

theorem last_apply (w : List ℤ) (a : ℤ) :
    last (k := k) (w++[a]) = sgn k ((a-1)*deg w) • right a (atom w) := by simp [last]

@[simp] theorem merge_ee (w : List ℤ) : merge (k := k) 1 1 w = 0 := by
  simp [merge,gradedMul]
@[simp] theorem merge_ue (w : List ℤ) : merge (k := k) 2 1 w = atom (3::w) := by
  simp [merge,gradedMul]
@[simp] theorem merge_eu (w : List ℤ) : merge (k := k) 1 2 w = atom (3::w) := by
  simp [merge,gradedMul]

theorem inside_run (n : ℕ) : inside (k := k) (run n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [run_front,run_front] 
      rw [run_front] at ih
      simp [inside,ih]

def before : ℕ → ℕ → BW k
  | 0,_ => 0
  | i+1,j => atom (glued i j)
def after : ℕ → ℕ → BW k
  | _,0 => 0
  | i,j+1 => atom (glued i j)

theorem inside_ins (i j : ℕ) :
    inside (k := k) (ins i j) = before i j - after i j := by
  induction i with
  | zero =>
    cases j with
    | zero => simp [inside,ins,before,after]
    | succ j =>
      have hr := inside_run (k := k) (j+1)
      rw [run_front] at hr
      change inside (2 :: run (j+1)) = _
      rw [run_front]
      simp only [inside,merge_ue,hr,map_zero,add_zero]
      simp [sgn,before,after,glued]
  | succ i ih =>
    cases i with
    | zero =>
      rw [ins_front]
      change inside (1::2::run j) = _
      change inside (2::run j) = _ at ih
      rw [inside,ih,merge_eu]
      cases j <;> simp [before,after,sgn,glued,run_front,sub_eq_add_neg]
    | succ i =>
      rw [ins_front,ins_front]
      rw [ins_front] at ih
      rw [inside,ih,merge_ee]
      cases j <;> simp [before,after,sgn,glued_front]

theorem I_p (n : ℕ) : I (p (k := k) n) = 0 := by rw [p,I_atom,inside_run]

/-- Pairwise cancellation for every divided index, not a finite test. -/
theorem I_h (n : ℕ) : I (h (k := k) n) = 0 := by
  unfold h
  simp only [map_sum,I_atom,inside_ins,Finset.sum_sub_distrib]
  cases n with
  | zero => simp [before,after]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ' (f := fun ij => after (k := k) ij.1 ij.2)]
    simp [before,after]

theorem F_p (n : ℕ) : F (p (k := k) (n+1)) = left 1 (p n) := by
  rw [p,F_atom,run_front,first]; rfl

theorem R_p (n : ℕ) : R (p (k := k) (n+1)) = right 1 (p n) := by
  rw [p,R_atom,run_back,last_apply]; simp [sgn,p]

theorem F_h (n : ℕ) : F (h (k := k) (n+1)) =
    left 2 (p (n+1)) + left 1 (h n) := by
  rw [h,Finset.Nat.sum_antidiagonal_succ]
  simp [map_sum,p,h,ins_front,first,show ins 0 (n+1) = 2::run (n+1) by rfl]

theorem R_h (n : ℕ) : R (h (k := k) (n+1)) =
    right 2 (p (n+1)) + right 1 (h n) := by
  rw [h,Finset.Nat.sum_antidiagonal_succ']
  simp only [map_add,map_sum,R_atom,ins_back,show ins (n+1) 0 = run (n+1) ++ [2] by rfl,last_apply]
  simp [sgn,p,h,map_sum,run_deg]

theorem shuffle_p_zero : dBar (p (k := k) 0) = 0 := by
  simp [dBar_apply,p,first,last,inside]

theorem shuffle_p_succ (n : ℕ) : dBar (p (k := k) (n+1)) =
    left 1 (p n) - right 1 (p n) := by rw [dBar_apply,F_p,R_p,I_p,map_zero,add_zero]

theorem shuffle_h_zero : dBar (h (k := k) 0) = left 2 (p 0) - right 2 (p 0) := by
  rw [dBar_apply,I_h,h_zero,F_atom,R_atom]
  simp [first,last,sgn,p,deg]

theorem shuffle_h_succ (n : ℕ) : dBar (h (k := k) (n+1)) =
    left 2 (p (n+1)) - right 2 (p (n+1)) + (left 1 (h n) - right 1 (h n)) := by
  rw [dBar_apply,F_h,R_h,I_h,map_zero,add_zero]; abel

#print axioms I_h
#print axioms shuffle_p_zero
#print axioms shuffle_p_succ
#print axioms shuffle_h_zero
#print axioms shuffle_h_succ
end HigherReconstruction.AbsoluteFixture.Shuffle

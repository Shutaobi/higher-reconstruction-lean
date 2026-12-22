import Mathlib.RingTheory.AdicCompletion.Basic
import HigherReconstruction.PeifferNodeLine

/-! # Order of a monomial on the polynomial node
In the first trivialization the node's natural degree is l+m
on s^l u^m t^i.  These are exactly powers of (s,u,v,w).
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

def cS : cone k := ⟨axis k,cone_mon k (1,0,0) (by
  change (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2*0+0;decide)⟩

def origin : Ideal (cone k) := Ideal.span {cS k,cU k,cV k,cW k}

def late (n : ℕ) : Set Weight := {p | n ≤ p.1 + p.2.1}

theorem late_mul {n m : ℕ} {x y : Overlap k}
    (hx : x ∈ Finsupp.supported k k (late n))
    (hy : y ∈ Finsupp.supported k k (late m)) :
    mul k x y ∈ Finsupp.supported k k (late (n+m)) := by
  rw [mul_sum]
  refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
  apply Finsupp.single_mem_supported
  have a : n ≤ p.1+p.2.1 := (Finsupp.mem_supported k _).mp hx hp
  have b : m ≤ q.1+q.2.1 := (Finsupp.mem_supported k _).mp hy hq
  change n+m ≤ p.1+q.1+(p.2.1+q.2.1)
  omega

theorem late_zero (x : Overlap k) : x ∈ Finsupp.supported k k (late 0) :=
  (Finsupp.mem_supported k _).mpr (fun _ _ => Nat.zero_le _)

def high (n : ℕ) : Ideal (cone k) where
  carrier := { x | (x.val : Weight →₀ k) ∈ Finsupp.supported k k (late n) }
  zero_mem' := (Finsupp.supported k k (late n)).zero_mem
  add_mem' hx hy := (Finsupp.supported k k (late n)).add_mem hx hy
  smul_mem' r x hx := by
    have h := late_mul k (n:=0) (m:=n) (x:=r.val) (y:=x.val) (late_zero k _) hx
    rw [zero_add] at h
    exact h

theorem first_power : origin k ≤ high k 1 := by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl|rfl)
  · exact Finsupp.single_mem_supported k 1 (a:=(1,0,0)) (s:=late 1) (by change 1 ≤ (1:ℕ);exact le_rfl)
  · exact Finsupp.single_mem_supported k 1 (a:=(0,1,0)) (s:=late 1) (by change 1 ≤ (1:ℕ);exact le_rfl)
  · exact Finsupp.single_mem_supported k 1 (a:=(0,1,2)) (s:=late 1) (by change 1 ≤ (1:ℕ);exact le_rfl)
  · exact Finsupp.single_mem_supported k 1 (a:=(0,1,1)) (s:=late 1) (by change 1 ≤ (1:ℕ);exact le_rfl)

theorem power_upper (n : ℕ) : origin k ^ n ≤ high k n := by
  induction n with
  | zero => exact fun x _ => late_zero k x.val
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    exact fun x hx y hy => late_mul k (n:=n) (m:=1) (x:=x.val) (y:=y.val)
      (ih hx) (first_power k hy)

#print axioms power_upper
end HigherReconstruction.ResidueDual.Node.Cech


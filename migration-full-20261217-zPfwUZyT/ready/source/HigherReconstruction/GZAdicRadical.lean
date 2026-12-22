import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Jacobson.Ideal

noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

abbrev level (n : ℕ) : Submodule R A := (I^n) • ⊤

theorem right {n : ℕ} {x : A} (hx : x ∈ level I n) (y : A) :
    x*y ∈ level I n := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (Submodule.mem_top)
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

theorem left {n : ℕ} {x : A} (hx : x ∈ level I n) (y : A) :
    y*x ∈ level I n := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem_smul hr (Submodule.mem_top)
  · intro a b ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb

theorem times {n m : ℕ} {x y : A} (hx : x ∈ level I n) (hy : y ∈ level I m) :
    x*y ∈ level I (n+m) := by
  rw [level,pow_add,Submodule.mul_smul]
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr a ha
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (left I hy a)
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

theorem powers {x : A} (hx : x ∈ level I 1) (n : ℕ) :
    x^n ∈ level I n := by
  induction n with
  | zero => simp [level]
  | succ n ih => rw [pow_succ]; exact times I ih hx

def geom (x : A) : ℕ → A
  | 0 => 0
  | n+1 => geom x n+x^n

theorem telescope (x : A) (n : ℕ) :
    geom x n * (1-x) = 1-x^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,add_mul,ih,mul_sub,mul_one,pow_succ]; abel

theorem cauchy {x : A} (hx : x ∈ level I 1) {m n : ℕ} (h : m ≤ n) :
    geom x m ≡ geom x n [SMOD level I m] := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    apply ih.trans
    rw [SModEq.sub_mem,geom,sub_add_cancel_left]
    apply Submodule.neg_mem
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hn) (powers I hx n)

theorem inclusion [IsAdicComplete I A] {x : A} (hx : x ∈ level I 1) :
    x ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A) := by
  rw [TwoSidedIdeal.mem_jacobson_iff]
  intro y
  let t := -(y*x)
  have ht : t ∈ level I 1 := Submodule.neg_mem _ (left I hx y)
  obtain ⟨L,hL⟩ := (inferInstance : IsPrecomplete I A).prec (cauchy I ht)
  refine ⟨L,?_⟩
  rw [TwoSidedIdeal.mem_bot]
  have H : L*(1-t) = 1 := by
    apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
    intro n
    rw [SModEq.sub_mem]
    have h := right I (SModEq.sub_mem.mp ((hL n).symm)) (1-t)
    rw [sub_mul,telescope] at h
    have z : L*(1-t)-1 = (L*(1-t)-(1-t^n)) - t^n := by abel
    rw [z]
    exact Submodule.sub_mem _ h (powers I ht n)
  have h : L*(1-t)-1=0 := sub_eq_zero.mpr H
  simpa only [t,sub_neg_eq_add,mul_add,mul_one,mul_assoc,← mul_assoc,add_comm (L:A)] using h

#print axioms inclusion
end HigherReconstruction.PCDual.GZ.AdicRadical


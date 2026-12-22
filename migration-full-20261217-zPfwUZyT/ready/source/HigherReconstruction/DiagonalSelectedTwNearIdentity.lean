import HigherReconstruction.ContactAdicTower
import Mathlib.RingTheory.Filtration
/-!
# Inverting an endomorphism trivial on the cotangent space
A direct geometric sum in the adic filtration.  Uses separatedness
for injection, completeness for the limit and no assumed continuity.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
open ContactFormal.Adic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  (m : Ideal A) (e : A →ₐ[k] A)
  (near : ∀ x, x - e x ∈ m^2)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500

include near in
theorem gain (n : ℕ) (x : A) (h : x ∈ m^n) : x - e x ∈ m^(n+1) := by
  induction n generalizing x with
  | zero => exact (Ideal.pow_le_pow_right (I:=m) (by decide : 0+1 ≤ 2)) (near x)
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on (C:=fun x : A => x - e x ∈ m^(n+1+1)) h ?_ ?_
    · intro a ha b hb
      have ea : e a ∈ m := by
        have v := m.sub_mem ha ((Ideal.pow_le_self (I:=m) (by decide : 2 ≠ 0)) (near a))
        simpa only [sub_sub_cancel] using v
      rw [map_mul,show a*b - e a*e b = (a-e a)*b + e a*(b-e b) by ring]
      apply Ideal.add_mem
      · rw [show n+1+1 = 2+n by omega,pow_add]
        exact Ideal.mul_mem_mul (near a) hb
      · rw [pow_succ']
        exact Ideal.mul_mem_mul ea (ih b hb)
    · intro a b ha hb
      rw [map_add,show a+b - (e a+e b) = a-e a + (b-e b) by abel]
      exact Ideal.add_mem _ ha hb

def approx (y : A) : ℕ → A
  | 0 => 0
  | n+1 => approx y n + (y - e (approx y n))

include near in
theorem improves (y : A) (n : ℕ) : y - e (approx e y n) ∈ m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [approx,map_add,← sub_sub]
    exact gain m e near n _ ih

include near in
theorem cauchy (y : A) (i j : ℕ) (ij : i ≤ j) :
    approx e y j - approx e y i ∈ m^i := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [approx,add_sub_right_comm]
    exact Ideal.add_mem _ ih ((Ideal.pow_le_pow_right h) (improves m e near y j))
variable [IsAdicComplete m A]

include near in
theorem reversible : Function.Bijective e := by
  constructor
  · intro a b eq
    apply cut_separates (k:=k) m
    intro n
    apply Ideal.Quotient.eq.mpr
    induction n with
    | zero => simp
    | succ n ih =>
      have g := gain m e near n _ ih
      simpa only [map_sub,eq,sub_self,sub_zero] using g
  · intro y
    have cv : Coherent (k:=k) m (fun i => cut (k:=k) m i (approx e y i)) := by
      intro i j ij
      rw [drop_cut]
      exact Ideal.Quotient.eq.mpr (cauchy m e near y i j ij)
    obtain ⟨x,hx⟩ := coherent_has_lift (k:=k) m _ cv
    refine ⟨x,Eq.symm (cut_separates (k:=k) m ?_)⟩
    intro n
    have q : x - approx e y n ∈ m^n := Ideal.Quotient.eq.mp (hx n)
    have r : x - approx e y n - e (x - approx e y n) ∈ m^n :=
      (Ideal.pow_le_pow_right (Nat.le_succ n)) (gain m e near n _ q)
    have t := Ideal.sub_mem _ q r
    rw [sub_sub_cancel,map_sub] at t
    apply Ideal.Quotient.eq.mpr
    have u := Ideal.sub_mem _ (improves m e near y n) t
    simpa only [sub_sub_sub_cancel_right] using u

#print axioms gain
#print axioms improves
#print axioms cauchy
#print axioms reversible
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
end

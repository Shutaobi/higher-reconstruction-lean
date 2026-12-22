import HigherReconstruction.DiagonalExpConvolution

/-!
# Comparing the two finite exponentials coefficient by coefficient
-/
noncomputable section
namespace HigherReconstruction.Characteristic.FlowExp
open Finset
variable {k U V W : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (P : Module.End k U) (Q : Module.End k V) (D : Module.End k W)
    (f : U →ₗ[k] V →ₗ[k] W)
    (u : U) (v : V) (w : W) (t : k)

def Leibniz (P : Module.End k U) (Q : Module.End k V) (D : Module.End k W)
    (f : U →ₗ[k] V →ₗ[k] W) (u : U) (v : V) : Prop :=
  ∀ i j, D (f ((⇑P)^[i] u) ((⇑Q)^[j] v)) =
    f (P ((⇑P)^[i] u)) ((⇑Q)^[j] v) + f ((⇑P)^[i] u) (Q ((⇑Q)^[j] v))

variable {P Q D f u v}

omit [CharZero k] in
theorem leibniz_term (h : Leibniz P Q D f u v) (i j : ℕ) :
    D (f (term P u t i) (term Q v t j)) =
      f (P (term P u t i)) (term Q v t j) + f (term P u t i) (Q (term Q v t j)) := by
  simp only [term,map_smul,LinearMap.smul_apply,h i j,smul_add]

theorem leibniz_rec (h : Leibniz P Q D f u v) (n : ℕ) :
    ((n+1 : ℕ) : k) • convolution f (term P u t) (term Q v t) (n+1) =
      t • D (convolution f (term P u t) (term Q v t) n) := by
  rw [split,←Finset.sum_add_distrib,convolution,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [recurrence,recurrence,leibniz_term t h,map_smul,LinearMap.smul_apply,map_smul,smul_add]

theorem term_convolution (h : Leibniz P Q D f u v) (n : ℕ) :
    term D (f u v) t n = convolution f (term P u t) (term Q v t) n := by
  induction n with
  | zero => simp [convolution,term]
  | succ n ih =>
    apply smul_right_injective W (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n+1 : ℕ) : k) ≠ 0)
    dsimp only
    rw [recurrence,leibniz_rec t h,ih]

#print axioms leibniz_rec
#print axioms term_convolution
end HigherReconstruction.Characteristic.FlowExp
end

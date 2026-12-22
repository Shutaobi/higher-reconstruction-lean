import HigherReconstruction.AbsoluteOddHom

/-!
# The lower-triangular action of a formal series on finite columns

One divided generator p_n is sent to ∑_{i+j=n} a_i p_j. Although a is a
formal series, all operations on columns are finite. The Cauchy product
is proved from composition on these columns, independently of HKR.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp PowerSeries
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- Lower triangular convolution; output has finite support. -/
def T (a : PowerSeries k) : Jets V →ₗ[k] Jets V :=
  Finsupp.lsum k (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, coeff p.1 a • lsingle p.2)

theorem T_single (a : PowerSeries k) (n : ℕ) (v : V) :
    T a (single n v) = ∑ p ∈ Finset.antidiagonal n, single p.2 (coeff p.1 a • v) := by
  rw [T,lsum_single]
  simp [LinearMap.sum_apply, smul_single]

theorem T_lower (a : PowerSeries k) (x : Jets V) :
    lower k (T a x) = T a (lower k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single n v =>
    cases n with
    | zero => simp [T_single]
    | succ n =>
      rw [lower_single_succ, T_single, Finset.Nat.sum_antidiagonal_succ',T_single]
      simp [map_sum]

theorem T_at_zero (a : PowerSeries k) (n : ℕ) (v : V) :
    T a (single n v) 0 = coeff n a • v := by
  cases n with
  | zero => simp [T_single]
  | succ n =>
    rw [T_single, Finset.Nat.sum_antidiagonal_succ']
    simp

theorem jets_ext_zero_lower {x y : Jets V} (h : x 0 = y 0)
    (hl : lower k x = lower k y) : x = y := by
  calc
    x = raise k (lower k x) + single 0 (x 0) := (raise_lower _).symm
    _ = y := by rw [hl,h,raise_lower]

theorem T_add (a b : PowerSeries k) (x : Jets V) : T (a+b) x = T a x + T b x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v h h' => rw [map_add,h,h',add_add_add_comm,map_add,map_add]
  | single n v => simp [T_single,add_smul,single_add, Finset.sum_add_distrib]

@[simp] theorem T_zero (x : Jets V) : T (0 : PowerSeries k) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v h h' => rw [map_add,h,h',add_zero]
  | single n v => simp [T_single]

@[simp] theorem T_one (x : Jets V) : T (1 : PowerSeries k) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v h h' => rw [map_add,h,h']
  | single n v =>
    induction n with
    | zero => simp [T_single]
    | succ n ih =>
      apply jets_ext_zero_lower (k := k)
      · simp [T_at_zero,coeff_one]
      · rw [T_lower,lower_single_succ,ih]

theorem T_mul_single_zero (a b : PowerSeries k) (n : ℕ) (v : V) :
    T a (T b (single n v)) 0 = T (a*b) (single n v) 0 := by
  rw [T_at_zero, mul_comm a b,coeff_mul,T_single b,map_sum,Finsupp.finset_sum_apply,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  rw [T_at_zero,smul_smul,mul_comm]

theorem T_mul (a b : PowerSeries k) (x : Jets V) : T a (T b x) = T (a*b) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add,map_add,h,h',map_add]
  | single n v =>
    induction n with
    | zero =>
      apply jets_ext_zero_lower (k := k) (T_mul_single_zero a b 0 v)
      simp [T_lower]
    | succ n ih =>
      apply jets_ext_zero_lower (k := k) (T_mul_single_zero a b _ v)
      rw [T_lower,T_lower,T_lower,lower_single_succ,ih]

variable {W' : Type u} [AddCommGroup W'] [Module k W']

theorem T_natural (a : PowerSeries k) (g : V →ₗ[k] W') (x : Jets V) :
    Finsupp.mapRange.linearMap g (T a x) = T a (Finsupp.mapRange.linearMap g x) := by
  have hs (n : ℕ) (v : V) :
      Finsupp.mapRange.linearMap g (single n v) = single n (g v) :=
    Finsupp.mapRange_single (hf := map_zero g)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single n v => simp [T_single,hs,map_sum]

theorem T_S (a : PowerSeries k) (x : W k) : S (T a x) = T a (S x) := T_natural a sMul x
theorem T_B (a : PowerSeries k) (x : W k) : B (T a x) = T a (B x) := T_natural a diffS x

theorem T_eval (a : PowerSeries k) (x : W k) : specialize (T a x) 0 = evalPS a x := by
  have h : specialize (T a x) = T a (specialize x) := T_natural a atOne x
  rw [h,evalPS_apply]
  generalize specialize x = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add,Finsupp.add_apply,h,h',map_add]
  | single n c => rw [T_at_zero,linearCombination_single]; exact mul_comm _ _

#print axioms T_lower
#print axioms T_mul
#print axioms T_eval
end HigherReconstruction.AbsoluteFixture

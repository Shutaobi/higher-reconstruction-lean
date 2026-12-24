import HigherReconstruction.OddRoofTailQuasi
import HigherReconstruction.HHBarUnfoldLaurent

/-! Remark 3.3 first relative actual array leaves. Period linearity is exact
slot balancing over the central Laurent period (not a mark on cohomology).
This module establishes the base definition, normalization along the actual
period, Reynolds averaging and odd-to-even restriction preservation.
No relative L∞/MC comparison is asserted here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
  HigherReconstruction.Characteristic.K.HExt
  HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k T : Type*} [Field k]
set_option maxHeartbeats 1000000

/-- Exponent increment is 1 in the even Laurent basis and 2 in the odd
Clifford basis. Each actual basis slot, at every integer power, pulls
the same central u^n out into the output coefficient. -/
def PeriodBalanced33 (s : ℤ) (f : Co k (T × ℤ)) : Prop :=
  ∀ (l r : List (T × ℤ)) (b : T) (i n : ℤ) (a : T) (m : ℤ),
    f (l ++ (b,i+s*n)::r) (a,m+s*n) = f (l ++ (b,i)::r) (a,m)

theorem periodBalanced_add33 {s : ℤ} {f g : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (hg : PeriodBalanced33 s g) :
    PeriodBalanced33 s (f+g) := by
  intro l r b i n a m
  simp only [Pi.add_apply,Finsupp.add_apply,hf l r b i n a m,hg l r b i n a m]

theorem periodBalanced_smul33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (c : k) : PeriodBalanced33 s (c • f) := by
  intro l r b i n a m
  simp only [Pi.smul_apply,Finsupp.smul_apply,hf l r b i n a m]

theorem periodBalanced_zero33 (s : ℤ) : PeriodBalanced33 s (0 : Co k (T × ℤ)) := by
  intro l r b i n a m
  rfl

theorem shift_coeff33 (n : ℤ) (z : T × ℤ) (x : Letters k (T × ℤ)) :
    Characteristic.Unfold.shift n x (z.1,z.2+n) = x z := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | single b c =>
    rw [Characteristic.Unfold.shift_single,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h : b = z
    · subst b
      simp
    · have ht : (b.1,b.2+n) ≠ (z.1,z.2+n) := by
        intro e
        apply h
        have he := Prod.mk.inj e
        have he1 : b.1 = z.1 := he.1
        have he2 : b.2+n = z.2+n := he.2
        exact Prod.ext he1 (by omega)
      simp [h,ht]

/-- Coefficient balancing really is output translation on the existing
finitely-supported array, not just a degree constraint. -/
theorem periodBalanced_slot33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (l r : List (T × ℤ)) (b : T) (i n : ℤ) :
    f (l ++ (b,i+s*n)::r) =
      Characteristic.Unfold.shift (s*n) (f (l ++ (b,i)::r)) := by
  ext z
  rcases z with ⟨a,j⟩
  let m := j-s*n
  have eqj : m+s*n=j := by dsimp [m]; omega
  have h := hf l r b i n a m
  have hshift := shift_coeff33 (k:=k) (s*n) (a,m) (f (l ++ (b,i)::r))
  change Characteristic.Unfold.shift (s*n) (f (l ++ (b,i)::r)) (a,m+s*n) =
    f (l ++ (b,i)::r) (a,m) at hshift
  rw [← hshift,eqj] at h
  exact h

theorem periodBalanced_of_slot33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : ∀ (l r : List (T × ℤ)) (b : T) (i n : ℤ),
      f (l ++ (b,i+s*n)::r) =
        Characteristic.Unfold.shift (s*n) (f (l ++ (b,i)::r))) :
    PeriodBalanced33 s f := by
  intro l r b i n a m
  rw [hf]
  exact shift_coeff33 (s*n) (a,m) _

/-- Ordinary unit normalization plus genuine relative balancing kills every
input taken from the period ring, not just the isolated field unit. -/
theorem periodBalanced_normal33 {s : ℤ} {u : T} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (hn : norm (u,0) f)
    (l r : List (T × ℤ)) (n : ℤ) : f (l ++ (u,s*n)::r) = 0 := by
  have h := periodBalanced_slot33 hf l r u 0 n
  have e : f (l ++ (u,0)::r) = 0 := hn _ (List.mem_append_right _ List.mem_cons_self)
  simpa only [zero_add,e,map_zero] using h

def periodBalancedSpace33 (s : ℤ) : Submodule k (Co k (T × ℤ)) where
  carrier := {f | PeriodBalanced33 s f}
  zero_mem' := periodBalanced_zero33 s
  add_mem' := fun hf hg => periodBalanced_add33 hf hg
  smul_mem' := fun c _ hf => periodBalanced_smul33 hf c

/-- On the physical odd array conjugation uses the actual q-exponent sign;
u-shifts are even, hence preserve both the input and output characters. -/
theorem periodBalanced_conjugate33 {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 2 f) : PeriodBalanced33 2 (conjugate f) := by
  intro l r b i n a m
  have hsum : degree chargeQ (l ++ (b,i+2*n)::r) =
      degree chargeQ (l ++ (b,i)::r) + 2*n := by
    simp only [degree,chargeQ,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  simp only [conjugate_eval,Finsupp.smul_apply,smul_eq_mul,push_sign]
  rw [hsum,sign_even,sign_even,hf l r b i n a m]

variable [CharZero k]

omit [CharZero k] in
theorem periodBalanced_avg33 {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 2 f) : PeriodBalanced33 2 (avg f) := by
  rw [avg_eval]
  exact periodBalanced_smul33 (periodBalanced_add33 hf (periodBalanced_conjugate33 hf)) _

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Palette k I)

/-- The original physical odd→even observer πf|E₀ is relative-balanced
without a fixedness premise. Reynolds averaging is used precisely as in
the already verified absolute restriction. -/
theorem periodBalanced_restrictFixed33 {f : Co k (P.S × ℤ)}
    (hf : PeriodBalanced33 2 f) (hfix : Fixed f) :
    PeriodBalanced33 1 (restrict P f) := by
  intro l r b i n a m
  rw [restrict_coefficient P hfix,restrict_coefficient P hfix]
  have h := hf (l.map twice) (r.map twice) b (2*i) n a (2*m)
  simpa only [List.map_append,List.map_cons,twice,one_mul,mul_add] using h

theorem periodBalanced_restrict33 {f : Co k (P.S × ℤ)}
    (hf : PeriodBalanced33 2 f) : PeriodBalanced33 1 (restrict P f) := by
  rw [← restrict_avg]
  exact periodBalanced_restrictFixed33 P (periodBalanced_avg33 hf) (avg_fixed f)

#print axioms periodBalanced_slot33
#print axioms periodBalanced_normal33
#print axioms periodBalanced_conjugate33
#print axioms periodBalanced_avg33
#print axioms periodBalanced_restrict33
end HigherReconstruction.OddRoof.Taylor

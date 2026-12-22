import HigherReconstruction.XZBarShuffle

/-!
# The shuffle respects deconcatenation and the degree-zero cup product

The suspended bar diagonal is implemented on words by taking all cuts
including both empty ends. The comparison is proved on every p_n and
ηp_n and evaluated against arbitrary linear functionals; equality with
Yoneda on the resolution is not assumed.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Double (k : Type u) [Zero k] := (List ℤ × List ℤ) →₀ k
def putLeft (u : List ℤ) : BW k →ₗ[k] Double k := lmapDomain k k (fun v => (u,v))
def putRight (v : List ℤ) : BW k →ₗ[k] Double k := lmapDomain k k (fun u => (u,v))
def push (a : ℤ) : Double k →ₗ[k] Double k := lmapDomain k k (fun uv => (a::uv.1,uv.2))
def tensorCell (u v : List ℤ) : Double k := single (u,v) 1

@[simp] theorem putLeft_atom (u v : List ℤ) : putLeft u (atom (k := k) v) = tensorCell u v :=
  Finsupp.mapDomain_single
@[simp] theorem putRight_atom (v u : List ℤ) : putRight v (atom (k := k) u) = tensorCell u v :=
  Finsupp.mapDomain_single
@[simp] theorem push_cell (a : ℤ) (u v : List ℤ) :
    push a (tensorCell (k := k) u v) = tensorCell (a::u) v := Finsupp.mapDomain_single

theorem push_left (a : ℤ) (u : List ℤ) (w : BW k) :
    push a (putLeft u w) = putLeft (a::u) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single v c => simp [push,putLeft]

theorem push_right (a : ℤ) (v : List ℤ) (w : BW k) :
    push a (putRight v w) = putRight v (pref a w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single u c => simp [push,putRight,pref]

def cuts : List ℤ → Double k
  | [] => tensorCell [] []
  | a::w => tensorCell [] (a::w) + push a (cuts w)

def diagonal : BW k →ₗ[k] Double k := linearCombination k cuts
@[simp] theorem diag_atom (w : List ℤ) : diagonal (atom (k := k) w) = cuts w := by
  simp [diagonal,atom]

theorem diagonal_pref (a : ℤ) (w : BW k) :
    diagonal (pref a w) = putLeft [] (pref a w) + push a (diagonal w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']; abel
  | single u c =>
    rw [show single u c = c • atom u by simp [atom,smul_single]]
    simp only [map_smul,pref_atom,diag_atom,cuts,putLeft_atom,smul_add]

theorem diagonal_p (n : ℕ) : diagonal (p (k := k) n) =
    ∑ ij ∈ Finset.antidiagonal n, tensorCell (run ij.1) (run ij.2) := by
  induction n with
  | zero => simp [p,cuts]
  | succ n ih =>
    rw [p_step,diagonal_pref,ih, Finset.Nat.sum_antidiagonal_succ]
    simp [p,run_front,map_sum]

theorem diagonal_h (n : ℕ) : diagonal (h (k := k) n) =
    ∑ ij ∈ Finset.antidiagonal n,
      (putRight (run ij.2) (h ij.1) + putLeft (run ij.1) (h ij.2)) := by
  induction n with
  | zero => simp [cuts,add_comm]
  | succ n ih =>
    rw [h_step,map_add,diagonal_pref,diagonal_pref,diagonal_p,ih]
    rw [Finset.Nat.sum_antidiagonal_succ]
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun ij =>
      putRight (run ij.2) (h (k := k) ij.1) + putLeft (run ij.1) (h ij.2))]
    simp only [map_add,map_sum,push_left,push_right,push_cell,run_zero,h_zero,
      putRight_atom,h_step,Finset.sum_add_distrib,p,pref_atom,run_front]
    abel

def pairWord (f g : BW k →ₗ[k] k) : Double k →ₗ[k] k :=
  linearCombination k (fun uv => gradedMul (deg uv.1) (deg uv.2)
    (f (atom uv.1)) (g (atom uv.2)))

theorem pair_cell (f g : BW k →ₗ[k] k) (u v : List ℤ) :
    pairWord f g (tensorCell u v) = gradedMul (deg u) (deg v) (f (atom u)) (g (atom v)) :=
  by simp [pairWord,tensorCell]

theorem pair_left (f g : BW k →ₗ[k] k) (i : ℕ) (w : BW k) :
    pairWord f g (putLeft (run i) w) = f (p i) * g w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',mul_add]
  | single v c =>
    rw [show single v c = c • atom v by simp [atom,smul_single]]
    simp [pair_cell,run_deg,gradedMul,p,mul_left_comm]

theorem pair_right (f g : BW k →ₗ[k] k) (i : ℕ) (w : BW k) :
    pairWord f g (putRight (run i) w) = f w * g (p i) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',add_mul]
  | single u c =>
    rw [show single u c = c • atom u by simp [atom,smul_single]]
    simp [pair_cell,run_deg,gradedMul,p,mul_assoc]

def barCup (f g : BW k →ₗ[k] k) : BW k →ₗ[k] k := (pairWord f g).comp diagonal
def readBar (f : BW k →ₗ[k] k) : PowerSeries k × PowerSeries k :=
  (PowerSeries.mk fun n => f (p n),PowerSeries.mk fun n => f (h n))

theorem barCup_read (f g : BW k →ₗ[k] k) :
    readBar (barCup f g) =
      ((readBar f).1*(readBar g).1,(readBar f).1*(readBar g).2+(readBar f).2*(readBar g).1) := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n
  · simp only [barCup,readBar,coeff_mk,LinearMap.comp_apply,diagonal_p,map_sum]
    simp [pair_cell,run_deg,gradedMul,coeff_mul,p]
  · simp [barCup,readBar,diagonal_h,map_sum,pair_left,pair_right,coeff_mul,
      Finset.sum_add_distrib,add_comm]

def restrict (f : BW k →ₗ[k] k) : cochains k 0 := writePS (readBar f).1 (readBar f).2

theorem barCup_yoneda (f g : BW k →ₗ[k] k) :
    restrict (barCup f g) = cochainProduct (restrict f) (restrict g) := by
  apply (absoluteCochainsEquiv k).injective
  change readPS (restrict (barCup f g)) = readPS (cochainProduct (restrict f) (restrict g))
  rw [cochain_coordinates]
  simp only [restrict,read_write,barCup_read]

#print axioms diagonal_p
#print axioms diagonal_h
#print axioms barCup_read
#print axioms barCup_yoneda
end HigherReconstruction.AbsoluteFixture.Shuffle

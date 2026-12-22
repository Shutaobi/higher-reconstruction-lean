import HigherReconstruction.D5GeoSpinorHYSubstStep

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorShiftedSlice
open CovariantChart
open FiniteWeighted (coverWeights)
open SpinorHYSubstStep (hyWeights hyEval)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K
local notation "Hom₀" => MvPowerSeries.IsWeightedHomogeneous

private theorem mono_grade (d : Bool →₀ ℕ) (c : K) :
    Hom₀ coverWeights (MvPowerSeries.monomial d c : S₀) (Finsupp.weight coverWeights d) := by
  intro e he
  exact congrArg (Finsupp.weight coverWeights) (MvPowerSeries.eq_of_coeff_monomial_ne_zero he)

private theorem const_grade (c : K) : Hom₀ coverWeights (MvPowerSeries.C c : S₀) 0 := by
  intro e he
  exact (@mono_grade K _ 0 c e he).trans (map_zero (Finsupp.weight coverWeights))

private theorem one_grade : Hom₀ coverWeights (1 : S₀) 0 := by
  intro e he
  exact @const_grade K _ 1 e he

private theorem axis_grade (j : Bool) :
    Hom₀ coverWeights (MvPowerSeries.X j : S₀) 1 := by
  intro e he
  exact (@mono_grade K _ (Finsupp.single j 1) 1 e he).trans
    ((Finsupp.weight_single coverWeights j 1).trans (one_smul ℕ (coverWeights j)))

private theorem neg_grade {f : S₀} {k : ℕ} (h : Hom₀ coverWeights f k) :
    Hom₀ coverWeights (-f) k := by
  intro e hn
  apply h
  intro hz
  rw [map_neg,hz,neg_zero] at hn
  exact hn rfl

private theorem pow_grade {f : S₀} {k : ℕ} (h : Hom₀ coverWeights f k) (n : ℕ) :
    Hom₀ coverWeights (f^n) (n*k) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact @one_grade K _
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem spinF_grade (ell : K) : Hom₀ coverWeights (spinF ell) 3 := by
  change Hom₀ coverWeights ((cubeU : S₀) + MvPowerSeries.C ell*cubeV) 3
  exact MvPowerSeries.IsWeightedHomogeneous.add (pow_grade (axis_grade false) 3)
    (MvPowerSeries.IsWeightedHomogeneous.mul (const_grade ell) (pow_grade (axis_grade true) 3))

theorem spinG_grade (ell : K) : Hom₀ coverWeights (spinG ell) 5 := by
  change Hom₀ coverWeights ((w : S₀)*(cubeU - MvPowerSeries.C ell*cubeV)) 5
  rw [sub_eq_add_neg]
  exact MvPowerSeries.IsWeightedHomogeneous.mul
    (MvPowerSeries.IsWeightedHomogeneous.mul (axis_grade false) (axis_grade true))
    (MvPowerSeries.IsWeightedHomogeneous.add (pow_grade (axis_grade false) 3)
      (neg_grade (MvPowerSeries.IsWeightedHomogeneous.mul (const_grade ell) (pow_grade (axis_grade true) 3))))

local notation "part" => MvPowerSeries.weightedHomogeneousComponent coverWeights

theorem homogeneous_mul_slice (g f : S₀) (shift n : ℕ)
    (hg : Hom₀ coverWeights g shift) :
    part (shift+n) (g*f) = g * part n f := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
  by_cases h : Finsupp.weight coverWeights d=shift+n
  · rw [if_pos h,MvPowerSeries.coeff_mul d g f,MvPowerSeries.coeff_mul d g (part n f)]
    apply Finset.sum_congr rfl
    intro v hv
    have hv₁ : v.1 + v.2 = d := Finset.mem_antidiagonal.mp hv
    have hsum : Finsupp.weight coverWeights v.1 + Finsupp.weight coverWeights v.2 = shift+n := by
      rw [← map_add,hv₁,h]
    by_cases he : Finsupp.weight coverWeights v.1=shift
    · have hv₂ : Finsupp.weight coverWeights v.2=n := by omega
      rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_pos hv₂]
    · have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero hg he
      simp only [hz,zero_mul]
  · rw [if_neg h]
    symm
    exact MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
      (MvPowerSeries.IsWeightedHomogeneous.mul hg
        (MvPowerSeries.isWeightedHomogeneous_weightedHomogeneousComponent coverWeights f n)) h



theorem spinF_eval_slice (ell : K) (f : S₀) (n : ℕ) :
    part (3+n) (spinF ell * hyEval f) =
      spinF ell * hyEval (MvPowerSeries.weightedHomogeneousComponent hyWeights n f) := by
  rw [homogeneous_mul_slice (spinF ell) (hyEval f) 3 n (spinF_grade ell),
    ←SpinorHYSubstStep.hyEval_slice]

theorem spinG_eval_slice (ell : K) (f : S₀) (n : ℕ) :
    part (5+n) (spinG ell * hyEval f) =
      spinG ell * hyEval (MvPowerSeries.weightedHomogeneousComponent hyWeights n f) := by
  rw [homogeneous_mul_slice (spinG ell) (hyEval f) 5 n (spinG_grade ell),
    ←SpinorHYSubstStep.hyEval_slice]

#print axioms spinF_eval_slice
#print axioms spinG_eval_slice
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorShiftedSlice
end

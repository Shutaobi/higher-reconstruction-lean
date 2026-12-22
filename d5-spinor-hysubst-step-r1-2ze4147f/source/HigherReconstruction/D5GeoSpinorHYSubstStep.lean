import HigherReconstruction.D5GeoSpinorFiniteSpan

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorHYSubstStep
open CovariantChart
open FiniteWeighted (coverWeights)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K
local notation "Hom₀" => MvPowerSeries.IsWeightedHomogeneous

def hyWeights : Bool → ℕ
  | false => 6
  | true => 4

def hyArgs : Bool → S₀
  | false => hSum
  | true => coverY

theorem hyArgs_subst : MvPowerSeries.HasSubst (hyArgs (K:=K)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro b
  cases b <;> simp [hyArgs,hSum,coverY,w,cubeU,cubeV,coverU,coverV]

def hyEval : S₀ →ₐ[K] S₀ := MvPowerSeries.substAlgHom (hyArgs_subst (K:=K))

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

private theorem pow_grade {f : S₀} {k : ℕ} (h : Hom₀ coverWeights f k) (n : ℕ) :
    Hom₀ coverWeights (f^n) (n*k) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact @one_grade K _
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

private theorem prod_grade {I : Type*} (s : Finset I) (f : I → S₀) (d : I → ℕ) :
    (∀ i ∈ s, Hom₀ coverWeights (f i) (d i)) →
    Hom₀ coverWeights (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty,Finset.sum_empty]
    exact @one_grade K _
  · intro j t hj ih h
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact MvPowerSeries.IsWeightedHomogeneous.mul (h j (Finset.mem_insert_self j t))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))


private theorem coord_grade (j : Bool) :
    Hom₀ coverWeights (hyArgs (K:=K) j) (hyWeights j) := by
  cases j
  · change Hom₀ coverWeights ((cubeU : S₀)^2 + cubeV^2) 6
    exact MvPowerSeries.IsWeightedHomogeneous.add
      (pow_grade (pow_grade (axis_grade false) 3) 2)
      (pow_grade (pow_grade (axis_grade true) 3) 2)
  · change Hom₀ coverWeights (((coverU : S₀)*coverV)^2) 4
    exact pow_grade (MvPowerSeries.IsWeightedHomogeneous.mul (axis_grade false) (axis_grade true)) 2

private theorem monomial_image_grade (e : Bool →₀ ℕ) :
    Hom₀ coverWeights (e.prod (fun j r => (hyArgs (K:=K) j)^r)) (Finsupp.weight hyWeights e) := by
  rw [Finsupp.weight_apply]
  change Hom₀ coverWeights (∏ i ∈ e.support, (hyArgs i)^(e i))
    (∑ i ∈ e.support, e i • hyWeights i)
  simp only [nsmul_eq_mul]
  exact prod_grade e.support _ _ (fun i _ => pow_grade (coord_grade i) (e i))

/-- Taking the literal 6/4 weight slice commutes with the given
substitution into the ordinary total-degree slice. -/
theorem hyEval_slice (f : S₀) (n : ℕ) :
    hyEval (MvPowerSeries.weightedHomogeneousComponent hyWeights n f) =
      MvPowerSeries.weightedHomogeneousComponent coverWeights n (hyEval f) := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent,hyEval,MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.coeff_subst hyArgs_subst (MvPowerSeries.weightedHomogeneousComponent hyWeights n f) d,
    MvPowerSeries.coeff_subst hyArgs_subst f d]
  by_cases hd : Finsupp.weight coverWeights d=n
  · rw [if_pos hd]
    apply congrArg (fun g : (Bool →₀ ℕ) → K => finsum g)
    funext e
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
    by_cases he : Finsupp.weight hyWeights e=n
    · rw [if_pos he]
    · have hne : Finsupp.weight coverWeights d ≠ Finsupp.weight hyWeights e :=
        fun h => he (h.symm.trans hd)
      have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
        (monomial_image_grade (K:=K) e) hne
      rw [if_neg he,hz,zero_smul,smul_zero]
  · rw [if_neg hd]
    have step : (fun e : Bool →₀ ℕ =>
      MvPowerSeries.coeff e (MvPowerSeries.weightedHomogeneousComponent hyWeights n f) •
        MvPowerSeries.coeff d (e.prod (fun j r => (hyArgs (K:=K) j)^r))) =
      (0 : (Bool →₀ ℕ) → K) := by
      funext e
      change _ = (0 : K)
      by_cases he : Finsupp.weight hyWeights e=n
      · have hne : Finsupp.weight coverWeights d ≠ Finsupp.weight hyWeights e :=
          fun h => hd (h.trans he)
        have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
          (monomial_image_grade (K:=K) e) hne
        rw [hz,smul_zero]
      · rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_neg he,zero_smul]
    rw [step]
    change (∑ᶠ _ : Bool →₀ ℕ, (0 : K)) = 0
    exact finsum_zero


#print axioms hyEval_slice
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorHYSubstStep
end

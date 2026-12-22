import HigherReconstruction.D5GeoFiniteFixed
import Mathlib.RingTheory.MvPowerSeries.Order

/-! Weight filtering of finite preimages for the same actual cover map.
The source weights are 8, 4, 6 and the target uses total degree.
No infinite preimage, completed ring comparison, or classifier is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteWeighted
open Chart (Axis Ring3)
open CovariantChart
open OrbitPolynomial (readPolynomial)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

local notation "S₀" => CoverSeries K
local notation "P₀" => MvPolynomial Bool K
local notation "A₀" => MvPolynomial Axis K
local notation "Hom₀" => MvPowerSeries.IsWeightedHomogeneous

def sourceWeights : Axis → ℕ
  | .x => 8
  | .u => 4
  | .z => 6

def coverWeights : Bool → ℕ := fun _ => 1

theorem source_weight_value (d : Axis →₀ ℕ) :
    Finsupp.weight sourceWeights d = 8*d Axis.x+4*d Axis.u+6*d Axis.z := by
  have hd : d = Finsupp.single Axis.x (d Axis.x) + Finsupp.single Axis.u (d Axis.u) +
      Finsupp.single Axis.z (d Axis.z) := by
    ext j
    cases j <;> simp
  calc
    _ = Finsupp.weight sourceWeights (Finsupp.single Axis.x (d Axis.x) +
      Finsupp.single Axis.u (d Axis.u) + Finsupp.single Axis.z (d Axis.z)) :=
      congrArg (Finsupp.weight sourceWeights) hd
    _ = _ := by
      simp only [map_add,Finsupp.weight_single,sourceWeights,Nat.nsmul_eq_mul]
      ring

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

private theorem coord_grade (ι : K) (j : Axis) :
    Hom₀ coverWeights (coordinates ι j) (sourceWeights j) := by
  have hw : Hom₀ coverWeights (w : S₀) 2 :=
    MvPowerSeries.IsWeightedHomogeneous.mul (axis_grade false) (axis_grade true)
  have hp : Hom₀ coverWeights ((cubeU : S₀)^2) 6 := pow_grade (pow_grade (axis_grade false) 3) 2
  have hq : Hom₀ coverWeights ((cubeV : S₀)^2) 6 := pow_grade (pow_grade (axis_grade true) 3) 2
  have hh : Hom₀ coverWeights (half : S₀) 0 := const_grade ((2 : K)⁻¹)
  have hd : Hom₀ coverWeights (hDiff : S₀) 6 := by
    change Hom₀ coverWeights ((cubeU : S₀)^2-cubeV^2) 6
    rw [sub_eq_add_neg]
    exact hp.add (neg_grade hq)
  have hs : Hom₀ coverWeights (hSum : S₀) 6 := hp.add hq
  cases j with
  | x =>
    change Hom₀ coverWeights ((half : S₀)*w*hDiff) (0+2+6)
    exact MvPowerSeries.IsWeightedHomogeneous.mul (MvPowerSeries.IsWeightedHomogeneous.mul hh hw) hd
  | u =>
    change Hom₀ coverWeights ((w : S₀)^2) 4
    exact pow_grade hw 2
  | z =>
    change Hom₀ coverWeights ((half : S₀)*MvPowerSeries.C ι*hSum) (0+0+6)
    exact MvPowerSeries.IsWeightedHomogeneous.mul
      (MvPowerSeries.IsWeightedHomogeneous.mul hh (const_grade ι)) hs

private theorem monomial_image_grade (ι : K) (e : Axis →₀ ℕ) :
    Hom₀ coverWeights (e.prod (fun j r => (coordinates ι j)^r)) (Finsupp.weight sourceWeights e) := by
  rw [Finsupp.weight_apply]
  change Hom₀ coverWeights (∏ i ∈ e.support, (coordinates ι i)^(e i))
    (∑ i ∈ e.support, e i • sourceWeights i)
  simp only [nsmul_eq_mul]
  exact prod_grade e.support _ _ (fun i _ => pow_grade (coord_grade ι i) (e i))

/-- Taking the literal 8/4/6 weight slice commutes with the given
substitution into the ordinary total-degree slice. -/
theorem ambient_component (ι : K) (f : Ring3 K) (n : ℕ) :
    ambient ι (MvPowerSeries.weightedHomogeneousComponent sourceWeights n f) =
      MvPowerSeries.weightedHomogeneousComponent coverWeights n (ambient ι f) := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent,ambient,MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.coeff_subst (coords_subst ι) (MvPowerSeries.weightedHomogeneousComponent sourceWeights n f) d,
    MvPowerSeries.coeff_subst (coords_subst ι) f d]
  by_cases hd : Finsupp.weight coverWeights d=n
  · rw [if_pos hd]
    apply congrArg (fun g : (Axis →₀ ℕ) → K => finsum g)
    funext e
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
    by_cases he : Finsupp.weight sourceWeights e=n
    · rw [if_pos he]
    · have hne : Finsupp.weight coverWeights d ≠ Finsupp.weight sourceWeights e :=
        fun h => he (h.symm.trans hd)
      have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
        (monomial_image_grade ι e) hne
      rw [if_neg he,hz,zero_smul,smul_zero]
  · rw [if_neg hd]
    have step : (fun e : Axis →₀ ℕ =>
      MvPowerSeries.coeff e (MvPowerSeries.weightedHomogeneousComponent sourceWeights n f) •
        MvPowerSeries.coeff d (e.prod (fun j r => (coordinates ι j)^r))) = 0 := by
      funext e
      change _ = (0 : K)
      by_cases he : Finsupp.weight sourceWeights e=n
      · have hne : Finsupp.weight coverWeights d ≠ Finsupp.weight sourceWeights e :=
          fun h => hd (h.trans he)
        have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
          (monomial_image_grade ι e) hne
        rw [hz,smul_zero]
      · rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_neg he,zero_smul]
    rw [step]
    change (∑ᶠ _ : Axis →₀ ℕ, (0 : K)) = 0
    exact finsum_zero

private def filterSource (n : ℕ) (q : A₀) : A₀ :=
  Finsupp.filter (fun e => Finsupp.weight sourceWeights e=n) q

private theorem filterSource_coeff (n : ℕ) (q : A₀) (e : Axis →₀ ℕ) :
    MvPolynomial.coeff e (filterSource n q) =
      if Finsupp.weight sourceWeights e=n then MvPolynomial.coeff e q else 0 :=
  Finsupp.filter_apply _ _ e

private theorem filterSource_coe (n : ℕ) (q : A₀) :
    (filterSource n q : Ring3 K) =
      MvPowerSeries.weightedHomogeneousComponent sourceWeights n (q : Ring3 K) := by
  apply MvPowerSeries.ext
  intro e
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent,MvPolynomial.coeff_coe,
    filterSource_coeff,MvPolynomial.coeff_coe]

variable [CharZero K]

/-- A homogeneous fixed finite polynomial has an actual preimage
homogeneous of the *same* degree for the source's true weights. -/
theorem weighted_polynomial_preimage (a b : K) (ha : a^2-a+1=0) (hb : b=a⁻¹)
    (ι : K) (hi : ι^2 = -1) (p : P₀) (n : ℕ)
    (hr : rotation a b (p:S₀)=(p:S₀)) (hs : reflection (p:S₀)=(p:S₀))
    (degree : Hom₀ coverWeights (p:S₀) n) :
    ∃ q : A₀, (∀ e ∈ q.support, Finsupp.weight sourceWeights e=n) ∧
      onCentral ι hi (readPolynomial q)=(p:S₀) := by
  obtain ⟨q,hq⟩ := FiniteFixed.polynomial_preimage a b ha hb ι hi p hr hs
  refine ⟨filterSource n q,?_,?_⟩
  · intro e he
    have hn := MvPolynomial.mem_support_iff.mp he
    rw [filterSource_coeff] at hn
    by_contra hd
    rw [if_neg hd] at hn
    exact hn rfl
  · change ambient ι ((filterSource n q : A₀) : Ring3 K)=(p:S₀)
    change ambient ι (q : Ring3 K)=(p:S₀) at hq
    rw [filterSource_coe,ambient_component,hq]
    exact (MvPowerSeries.isWeightedHomogeneous_iff_eq_weightedHomogeneousComponent.mp degree).symm

#print axioms source_weight_value
#print axioms ambient_component
#print axioms weighted_polynomial_preimage

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteWeighted
end

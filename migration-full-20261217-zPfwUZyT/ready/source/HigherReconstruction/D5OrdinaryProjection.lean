import HigherReconstruction.D5OrdinaryAdic
import HigherReconstruction.D5OrdinaryLeading
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Actual coefficient and polynomial projections for the ordinary
degree-two and degree-three part of the D5 contact argument. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.OrdinaryProjection
open V Singular OrdinaryLeading OrdinaryFamilyJet
open MvPowerSeries (X C constantCoeff)
variable {K : Type*} [Field K]
local notation "m" => ordinary K

def linearCoefficient (f : S K) (j : V) : K :=
  MvPowerSeries.coeff (Finsupp.single j 1) f

def linearPoly (f : S K) : MvPolynomial V K := lin4 (linearCoefficient f)

def linearApprox (f : S K) : S K := (linearPoly f : MvPolynomial V K)

theorem linear_cast (f : S K) :
    linearApprox f = C (linearCoefficient f t)*X t + C (linearCoefficient f y)*X y +
      C (linearCoefficient f z)*X z + C (linearCoefficient f x)*X x := by
  simp [linearApprox,linearPoly,lin4,lin3]

@[simp] theorem linear_constant (f : S K) : constantCoeff (linearApprox f) = 0 := by
  rw [linear_cast]
  simp

@[simp] theorem linear_read (f : S K) (j : V) :
    linearCoefficient (linearApprox f) j = linearCoefficient f j := by
  rw [linear_cast]
  cases j <;> simp [linearCoefficient,X,MvPowerSeries.coeff_monomial,
    Finsupp.single_left_inj (one_ne_zero : (1:ℕ) ≠ 0)]

theorem constant_ordinary {f : S K} (hf : constantCoeff f = 0) : f ∈ m := by
  rw [← pow_one m]
  exact ordinary_order (order_one_le_of_const_zero f hf)

theorem linear_remainder {f : S K} (hf : constantCoeff f = 0) :
    f - linearApprox f ∈ m^2 := by
  apply ordinary_order
  apply MvPowerSeries.nat_le_order
  intro d hd
  by_cases h0 : d.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff d).mp h0, MvPowerSeries.coeff_zero_eq_constantCoeff]
    simp [hf]
  · obtain ⟨j,hj⟩ := degree_one_single d (by omega)
    rw [hj,map_sub]
    change linearCoefficient f j - linearCoefficient (linearApprox f) j = 0
    rw [linear_read,sub_self]

theorem unit_remainder (u : S K) : u - C (constantCoeff u) ∈ m :=
  constant_ordinary (by simp)

theorem unit_constant_ne_zero {u : S K} (hu : IsUnit u) :
    constantCoeff u ≠ 0 := (hu.map constantCoeff).ne_zero

theorem map_ordinary_of_coords (f : S K →ₐ[K] S K)
    (h : ∀ j : V, constantCoeff (f (X j)) = 0) :
    Ideal.map f m ≤ m := by
  rw [ordinary,Ideal.map_span,Ideal.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact constant_ordinary (h j)

theorem preserves_ordinary (f : S K →ₐ[K] S K)
    (h : ∀ j : V, constantCoeff (f (X j)) = 0) (n : ℕ)
    {a : S K} (ha : a ∈ m^n) : f a ∈ m^n := by
  have him := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at him
  exact (pow_le_pow_left' (map_ordinary_of_coords f h) n) him

theorem subAt_preserves (a : V → S K) (h : ∀ j, constantCoeff (a j)=0) (n : ℕ)
    {f : S K} (hf : f ∈ m^n) : subAt a h f ∈ m^n :=
  preserves_ordinary _ (fun j => by rw [subAt_X]; exact h j) n hf

def killX : S K →ₐ[K] S K :=
  subAt (fun j => if j = x then 0 else X j) (by intro j; by_cases h : j=x <;> simp [h])

@[simp] theorem killX_X (j : V) : killX (X j) = (if j=x then 0 else X j : S K) :=
  subAt_X _ _ j

@[simp] theorem killX_C (a : K) : (killX (C a) : S K) = C a := killX.commutes a

theorem killX_preserves (n : ℕ) {f : S K} (hf : f ∈ m^n) :
    killX f ∈ m^n :=
  preserves_ordinary _ (fun j => by rw [killX_X]; split <;> simp) n hf

theorem killed_linear (f : S K) :
    killX (linearApprox f) = ((lin3 (linearCoefficient f) : MvPolynomial V K) : S K) := by
  rw [linear_cast]
  simp [lin3]

theorem polynomial_zero_of_low_degree {p : MvPolynomial V K} {n : ℕ}
    (hp : p.totalDegree < n) (hq : (p : S K) ∈ m^n) : p = 0 := by
  have ho := order_ordinary hq
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d.degree < n
  · rw [← MvPolynomial.coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order ((ENat.coe_lt_coe.mpr hd).trans_le ho)
  · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change p.totalDegree < d.degree
      omega)

theorem polynomial_eq_of_low_degree {p q : MvPolynomial V K} {n : ℕ}
    (hp : (p-q).totalDegree < n) (hq : (↑(p-q) : S K) ∈ m^n) : p=q :=
  sub_eq_zero.mp (polynomial_zero_of_low_degree hp hq)

open MvPolynomial (totalDegree_add totalDegree_sub totalDegree_mul totalDegree_pow)

theorem scalarVar_deg (b : K) (j : V) :
    (MvPolynomial.C b * MvPolynomial.X j).totalDegree ≤ 1 := by
  simpa using totalDegree_mul (MvPolynomial.C b) (MvPolynomial.X j)

theorem lin3_deg (a : V→K) : (lin3 a).totalDegree ≤ 1 := by
  have h1 := scalarVar_deg (a t) t
  have h2 := scalarVar_deg (a y) y
  have h3 := scalarVar_deg (a z) z
  have h12 := totalDegree_add (MvPolynomial.C (a t)*MvPolynomial.X t)
    (MvPolynomial.C (a y)*MvPolynomial.X y)
  have h123 := totalDegree_add ((MvPolynomial.C (a t)*MvPolynomial.X t)+
    (MvPolynomial.C (a y)*MvPolynomial.X y)) (MvPolynomial.C (a z)*MvPolynomial.X z)
  unfold lin3
  omega

theorem lin4_deg (a : V→K) : (lin4 a).totalDegree ≤ 1 := by
  have h3 := lin3_deg a
  have h4 := scalarVar_deg (a x) x
  have h := totalDegree_add (lin3 a) (MvPolynomial.C (a x)*MvPolynomial.X x)
  unfold lin4
  omega

theorem cast_sub (p q : MvPolynomial V K) :
    (↑(p-q) : S K) = (p : S K) - (q : S K) :=
  MvPolynomial.coeToMvPowerSeries.ringHom.map_sub p q

theorem quad_from_mem (u : K) (f : S K)
    (he : C u * linearApprox f ^ 2 - X x^2 ∈ m^3) :
    MvPolynomial.C u * (lin4 (linearCoefficient f))^2 = MvPolynomial.X x^2 := by
  apply polynomial_eq_of_low_degree (n:=3)
  · have a := lin4_deg (linearCoefficient f)
    have b := totalDegree_pow (lin4 (linearCoefficient f)) 2
    have b' := totalDegree_mul (MvPolynomial.C u) ((lin4 (linearCoefficient f))^2)
    have c := MvPolynomial.totalDegree_X_pow (R:=K) x 2
    have h := totalDegree_sub (MvPolynomial.C u * (lin4 (linearCoefficient f))^2)
      (MvPolynomial.X x^2)
    rw [MvPolynomial.totalDegree_C] at b'
    omega
  · simpa [linearApprox,linearPoly,cast_sub] using he

theorem cubic_from_mem (u : K) (f g : S K)
    (he : C u * killX (linearApprox f) * killX (linearApprox g)^2 - X y * X z^2 ∈ m^4) :
    MvPolynomial.C u * lin3 (linearCoefficient f) * (lin3 (linearCoefficient g))^2 =
      MvPolynomial.X y * MvPolynomial.X z^2 := by
  apply polynomial_eq_of_low_degree (n:=4)
  · have a := lin3_deg (linearCoefficient f)
    have b := lin3_deg (linearCoefficient g)
    have c := totalDegree_pow (lin3 (linearCoefficient g)) 2
    have d := totalDegree_mul (MvPolynomial.C u) (lin3 (linearCoefficient f))
    rw [MvPolynomial.totalDegree_C] at d
    have hL := totalDegree_mul (MvPolynomial.C u*lin3 (linearCoefficient f))
      ((lin3 (linearCoefficient g))^2)
    have hR := totalDegree_mul (MvPolynomial.X (R:=K) y) (MvPolynomial.X z^2)
    rw [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_X_pow] at hR
    have h := totalDegree_sub (MvPolynomial.C u * lin3 (linearCoefficient f) *
      (lin3 (linearCoefficient g))^2) (MvPolynomial.X y * MvPolynomial.X z^2)
    omega
  · simpa [killed_linear,cast_sub] using he

theorem lin4_only_x {a : V→K} (ht : a t=0) (hy : a y=0) (hz : a z=0) :
    lin4 a = MvPolynomial.C (a x)* MvPolynomial.X x := by simp [lin4,lin3,ht,hy,hz]

end HigherReconstruction.D5Contact.Formal.OrdinaryProjection
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.linear_remainder
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.subAt_preserves
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.killed_linear
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.polynomial_eq_of_low_degree
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.quad_from_mem
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.cubic_from_mem

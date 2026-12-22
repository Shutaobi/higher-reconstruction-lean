import HigherReconstruction.D5GeoFiniteOrbits
import HigherReconstruction.D5GeoOrbitPolynomial

/-! Finite fixed polynomial preimages in the *actual* D5 central map.
No completed fixed-ring comparison, weighted lift, or classifier. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteFixed
open Chart (Axis Ring3)
open CovariantChart
open ReflectionCoeff (Index swapped swapped_false swapped_true)
open OrbitPolynomial (readPolynomial symmetric antisymmetric)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

local notation "S₀" => CoverSeries K
local notation "P₀" => MvPolynomial Bool K
local notation "A₀" => MvPolynomial Axis K
local notation "U₀" => (coverU : S₀)
local notation "V₀" => (coverV : S₀)
local notation "W₀" => (w : S₀)
local notation "P₆" => ((cubeU : S₀)^2)
local notation "Q₆" => ((cubeV : S₀)^2)
local notation "Xₚ" => (MvPolynomial.X Axis.x : A₀)
local notation "Yₚ" => (MvPolynomial.X Axis.u : A₀)

private theorem monomial_word (d : Index) (c : K) :
    ((MvPolynomial.monomial d c : P₀) : S₀) =
      MvPowerSeries.C c * (U₀^(d false)*V₀^(d true)) := by
  have hd : Finsupp.single false (d false) + Finsupp.single true (d true) = d := by
    ext j
    cases j <;> simp
  change ((MvPolynomial.monomial d c : P₀) : S₀) =
    MvPowerSeries.C c * ((MvPowerSeries.X false)^(d false)*(MvPowerSeries.X true)^(d true))
  rw [MvPolynomial.coe_monomial,MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial,one_mul,hd]
  rw [←MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial,zero_add,mul_one]

private theorem w_expand (m : ℕ) : W₀^m = U₀^m*V₀^m := by
  rw [w,mul_pow]

private theorem p_expand (n : ℕ) : P₆^n = U₀^(6*n) := by
  calc
    _ = (U₀^3)^(2*n) := (pow_mul (U₀^3) 2 n).symm
    _ = U₀^(3*(2*n)) := (pow_mul U₀ 3 (2*n)).symm
    _ = _ := congrArg (fun i : ℕ => U₀^i) (Nat.mul_assoc 3 2 n).symm

private theorem q_expand (n : ℕ) : Q₆^n = V₀^(6*n) := by
  calc
    _ = (V₀^3)^(2*n) := (pow_mul (V₀^3) 2 n).symm
    _ = V₀^(3*(2*n)) := (pow_mul V₀ 3 (2*n)).symm
    _ = _ := congrArg (fun i : ℕ => V₀^i) (Nat.mul_assoc 3 2 n).symm

private theorem left_expand (m n : ℕ) : W₀^m*P₆^n = U₀^(m+6*n)*V₀^m := by
  rw [w_expand m,p_expand n,pow_add U₀ m (6*n)]
  ring

private theorem right_expand (m n : ℕ) : W₀^m*Q₆^n = U₀^m*V₀^(m+6*n) := by
  rw [w_expand m,q_expand n,pow_add V₀ m (6*n)]
  ring

private theorem pair_read (d : Index) (m n : ℕ) (dx : d false=m+6*n) (dy : d true=m) (c : K) :
    ((MvPolynomial.monomial d c +
      MvPolynomial.monomial (swapped d) (c*(-1:K)^(d false)) : P₀) : S₀) =
        MvPowerSeries.C c*(W₀^m*(P₆^n+MvPowerSeries.C ((-1:K)^m)*Q₆^n)) := by
  have h6 : (-1:K)^6=1 := by norm_num
  have hsign : (-1:K)^(d false)=(-1:K)^m := by
    rw [dx,pow_add (-1:K) m (6*n),pow_mul (-1:K) 6 n,h6,one_pow,mul_one]
  calc
    _ = MvPowerSeries.C c*(W₀^m*P₆^n) + MvPowerSeries.C (c*(-1:K)^m)*(W₀^m*Q₆^n) := by
      rw [MvPolynomial.coe_add,monomial_word,monomial_word,swapped_false,swapped_true,
        hsign,dx,dy,left_expand,right_expand]
    _ = _ := by rw [map_mul]; ring

variable [CharZero K]

private abbrev wordRead (ι : K) (hi : ι^2 = -1) : A₀ →ₐ[K] S₀ :=
  (onCentral ι hi).comp readPolynomial

private theorem word_C (ι : K) (hi : ι^2 = -1) (c : K) :
    wordRead ι hi (MvPolynomial.C c) = MvPowerSeries.C c := by
  rw [MvPolynomial.algHom_C,MvPowerSeries.c_eq_algebraMap]

private theorem diag_mem (ι : K) (hi : ι^2 = -1) (d : Index) (m : ℕ)
    (dx : d false=2*m) (dy : d true=2*m) (c : K) :
    ((MvPolynomial.monomial d c : P₀) : S₀) ∈ (wordRead ι hi).range := by
  refine (wordRead ι hi).mem_range.mpr ⟨MvPolynomial.C c * Yₚ^m,?_⟩
  rw [map_mul,word_C]
  change MvPowerSeries.C c * onCentral ι hi (readPolynomial (Yₚ^m)) = _
  rw [OrbitPolynomial.diagonal_read,monomial_word,dx,dy,w_expand (2*m)]

private theorem pair_mem (ι : K) (hi : ι^2 = -1) (d : Index) (m n : ℕ)
    (dx : d false=m+6*n) (dy : d true=m) (c : K) :
    ((MvPolynomial.monomial d c +
      MvPolynomial.monomial (swapped d) (c*(-1:K)^(d false)) : P₀) : S₀) ∈
        (wordRead ι hi).range := by
  let q := m/2
  have sms : m=2*q ∨ m=2*q+1 := by dsimp [q]; omega
  have hp := pair_read d m n dx dy c
  rcases sms with he | ho
  · have hsign : (-1:K)^(2*q)=1 := by
      rw [pow_mul (-1:K) 2 q]
      norm_num
    rw [he,hsign,map_one,one_mul] at hp
    refine (wordRead ι hi).mem_range.mpr ⟨MvPolynomial.C c * (Yₚ^q*symmetric ι n),?_⟩
    rw [map_mul,word_C]
    change MvPowerSeries.C c * onCentral ι hi (readPolynomial (Yₚ^q*symmetric ι n)) = _
    rw [OrbitPolynomial.even_read,hp]
  · have hsign : (-1:K)^(2*q+1) = -1 := by
      rw [pow_succ (-1:K) (2*q),pow_mul (-1:K) 2 q]
      norm_num
    rw [ho,hsign,map_neg,map_one,neg_one_mul,←sub_eq_add_neg] at hp
    refine (wordRead ι hi).mem_range.mpr
      ⟨MvPolynomial.C c * ((2:A₀)*Xₚ*Yₚ^q*antisymmetric ι n),?_⟩
    rw [map_mul,word_C]
    change MvPowerSeries.C c * onCentral ι hi
      (readPolynomial ((2:A₀)*Xₚ*Yₚ^q*antisymmetric ι n)) = _
    rw [OrbitPolynomial.odd_read,hp]

/-- Every actual fixed finite polynomial has a finite source polynomial
under the *same* quotient-to-cover homomorphism. Here finite means the
target is a multivariate polynomial before its inclusion in the completion. -/
theorem polynomial_preimage (a b : K) (ha : a^2-a+1=0) (hb : b=a⁻¹)
    (ι : K) (hi : ι^2 = -1) (p : P₀)
    (hr : rotation a b (p:S₀)=(p:S₀)) (hs : reflection (p:S₀)=(p:S₀)) :
    ∃ q : A₀, onCentral ι hi (readPolynomial q)=(p:S₀) := by
  let inc : P₀ →+* S₀ := MvPolynomial.coeToMvPowerSeries.ringHom
  have eqSum := congrArg inc (FiniteOrbits.finite_partition p hs)
  rw [map_add,map_sum,map_sum] at eqSum
  have span : (p:S₀) ∈ (wordRead ι hi).range := by
    change inc p ∈ (wordRead ι hi).range
    rw [eqSum]
    apply Subalgebra.add_mem
    · apply Subalgebra.sum_mem
      intro d hd
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hd
      have hn : MvPowerSeries.coeff d (p:S₀) ≠ 0 := by
        simpa only [MvPolynomial.coeff_coe] using MvPolynomial.mem_support_iff.mp hm
      rcases FiniteOrbits.representative_shape a b ha hb (p:S₀) hr hs d hn (le_of_eq he.symm) with
        ⟨m,dx,dy⟩ | ⟨m,n,hn,dx,dy,_⟩
      · exact diag_mem ι hi d m dx dy (p.coeff d)
      · exfalso
        omega
    · apply Subalgebra.sum_mem
      intro d hd
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hd
      have hn : MvPowerSeries.coeff d (p:S₀) ≠ 0 := by
        simpa only [MvPolynomial.coeff_coe] using MvPolynomial.mem_support_iff.mp hm
      rcases FiniteOrbits.representative_shape a b ha hb (p:S₀) hr hs d hn he.le with
        ⟨m,dx,dy⟩ | ⟨m,n,_,dx,dy,_⟩
      · exfalso
        omega
      · exact pair_mem ι hi d m n dx dy (p.coeff d)
  exact (wordRead ι hi).mem_range.mp span

#print axioms polynomial_preimage

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteFixed
end

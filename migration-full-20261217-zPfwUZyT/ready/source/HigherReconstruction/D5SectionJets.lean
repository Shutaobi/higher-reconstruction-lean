import HigherReconstruction.D5SingularSection

/-! # Ordinary error powers and the first four section coefficients -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Singular

open MvPowerSeries (C X)
open V
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
local notation "T₁" => (PowerSeries.X : O K)
local notation "C₁" => PowerSeries.C

set_option maxRecDepth 8192

/-- Ordinary maximal-ideal filtration in the variables of the manuscript. -/
def ordinary (K : Type*) [Field K] : Ideal (S K) :=
  Ideal.span (Set.range fun j : V => (X j : S K))

def tIdeal (K : Type*) [Field K] : Ideal (O K) := Ideal.span {(PowerSeries.X : O K)}

theorem deriv_drop_one (I : Ideal (S K)) (j : V) (n : ℕ) {f : S K}
    (hf : f ∈ I^(n+1)) : deriv j f ∈ I^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun a : S K => deriv j a ∈ I^(n+1)) hf ?_ ?_
    · intro a ha b hb
      rw [deriv_mul]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      · exact Ideal.mul_mem_right _ _ ha
    · intro a b ha hb
      rw [deriv_add]
      exact Ideal.add_mem _ ha hb

theorem section_map_ordinary (c : K) :
    Ideal.map (singSection c) (ordinary K) ≤ tIdeal K := by
  rw [ordinary,Ideal.map_span,Ideal.span_le]
  rintro a ⟨_,⟨j,rfl⟩,rfl⟩
  change singSection c (X j) ∈ tIdeal K
  rw [tIdeal,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,singSection_X]
  cases j <;> simp [sectionVars,b1,b3,b4,b5,rootCore_const_zero,PowerSeries.constantCoeff_X]

theorem section_pow_mem (c : K) (n : ℕ) {f : S K} (hf : f ∈ (ordinary K)^n) :
    singSection c f ∈ (tIdeal K)^n := by
  have hh := Ideal.mem_map_of_mem (singSection c) hf
  rw [Ideal.map_pow] at hh
  exact pow_le_pow_left' (section_map_ordinary c) n hh

theorem order_of_tIdeal (n : ℕ) {f : O K} (hf : f ∈ (tIdeal K)^n) : (n : ℕ∞) ≤ f.order := by
  rw [tIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hf
  obtain ⟨p,rfl⟩ := hf
  rw [PowerSeries.order_mul,PowerSeries.order_X_pow]
  exact le_add_right le_rfl

/-- Differentiate an actual ordinary contact congruence before
restricting to the section. The order drops by precisely the allowed
one in the error bound; no assumed weighted invariance is used. -/
theorem evaluated_contact_orders [CharZero K] {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ (ordinary K)^23) :
    singSection c' (φ (H_c c)) ∈ (tIdeal K)^23 ∧
      ∀ j : V, singSection c' (deriv j (φ (H_c c))) ∈ (tIdeal K)^22 := by
  have h := section_pow_mem c' 23 he
  simp only [map_sub,map_mul,section_H_zero,sub_zero] at h
  have hs := hu.map (singSection c')
  have h0 := (Ideal.unit_mul_mem_iff_mem ((tIdeal K)^23) hs).mp h
  refine ⟨h0,?_⟩
  intro j
  have h1 := section_pow_mem c' 22 (deriv_drop_one (ordinary K) j 22 he)
  rw [Leading.series_deriv_sub,map_sub,section_dH_zero,sub_zero,deriv_mul,map_add,map_mul,map_mul] at h1
  have hd : singSection c' (deriv j u) * singSection c' (φ (H_c c)) ∈ (tIdeal K)^22 :=
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by decide : 22 ≤ 23) h0)
  have h2 := Ideal.sub_mem _ h1 hd
  rw [add_sub_cancel_left] at h2
  exact (Ideal.unit_mul_mem_iff_mem ((tIdeal K)^22) hs).mp h2

/-- Exact linear system for the four barred derivatives. The missing
step after this theorem is to supply invertibility of its actual
evaluated Jacobian (or another justified cancellation). -/
theorem evaluated_chain_ideal [CharZero K] {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ (ordinary K)^23) (j : V) :
    let σ := singSection c'
    σ (deriv j (φ 𝕋))*σ (φ (deriv t (H_c c))) +
    σ (deriv j (φ 𝕐))*σ (φ (deriv y (H_c c))) +
    σ (deriv j (φ ℤz))*σ (φ (deriv z (H_c c))) +
    σ (deriv j (φ 𝕏))*σ (φ (deriv x (H_c c))) ∈ (tIdeal K)^22 := by
  have h := (evaluated_contact_orders hu he).2 j
  rw [chain_H_c] at h
  simpa only [map_add,map_mul] using h


/-- Exact monomial evaluation used to compare the first four coefficients. -/
theorem section_prod (c : K) (i : Exp) :
    (i.prod fun u n => (sectionVars c u)^n) =
      T₁^(i t)*((sectionVars c y)^(i y)*((sectionVars c z)^(i z)*0^(i x))) := by
  have h := MvPowerSeries.substAlgHom_monomial (section_canSubst c) i (1 : K)
  simp only [map_one,one_mul] at h
  rw [← h]
  change singSection c (MvPowerSeries.monomial i 1) = _
  rw [← exponent_read i,monomial_factor]
  -- monomial_factor is stated for our four-coordinate encoding.
  simp only [exponent_read]
  simp [map_mul,map_pow,singSection_X,sectionVars,readExp]

theorem pure_t_exponent (i : Exp) (hy : i y=0) (hz : i z=0) (hx : i x=0) :
    i = Finsupp.single t (i t) := by
  ext j
  cases j <;> simp [hy,hz,hx]

theorem section_monomial_coeff_low [CharZero K] (c : K) (i : Exp) (n : ℕ) (hn : n<4) :
    PowerSeries.coeff n (i.prod fun u d => (sectionVars c u)^d) =
      if i=Finsupp.single t n then 1 else 0 := by
  rw [section_prod]
  by_cases hx : i x=0
  · rw [hx,pow_zero,mul_one]
    by_cases hY : i y=0
    · by_cases hZ : i z=0
      · have hEq : i=Finsupp.single t n ↔ i t=n := by
          constructor
          · intro h; simpa using congrArg (fun e : Exp => e t) h
          · intro h; exact (pure_t_exponent i hY hZ hx).trans (by rw [h])
        simp only [hEq,hY,hZ,pow_zero,mul_one,PowerSeries.coeff_X_pow,eq_comm]
      · have hne : i ≠ Finsupp.single t n := by intro h; apply hZ; simp [h]
        rw [if_neg hne,hY,pow_zero,one_mul]
        have hZord : (sectionVars c z).order=6 := by rw [← singSection_X]; exact section_order_Z c
        apply PowerSeries.coeff_of_lt_order
        rw [PowerSeries.order_mul,PowerSeries.order_X_pow,PowerSeries.order_pow,hZord,nsmul_eq_mul]
        change (n : ℕ∞) < (i t : ℕ∞) + (i z : ℕ∞) * ((6 : ℕ) : ℕ∞)
        rw [← ENat.coe_mul,← ENat.coe_add,ENat.coe_lt_coe]; omega
    · have hne : i ≠ Finsupp.single t n := by intro h; apply hY; simp [h]
      rw [if_neg hne]
      have hYord : (sectionVars c y).order=4 := by rw [← singSection_X]; exact section_order_Y c
      have hZord : (sectionVars c z).order=6 := by rw [← singSection_X]; exact section_order_Z c
      apply PowerSeries.coeff_of_lt_order
      rw [PowerSeries.order_mul,PowerSeries.order_X_pow,PowerSeries.order_mul,PowerSeries.order_pow,
        PowerSeries.order_pow,hYord,hZord,nsmul_eq_mul,nsmul_eq_mul]
      change (n : ℕ∞) < (i t : ℕ∞) + ((i y : ℕ∞)*((4:ℕ):ℕ∞)+ (i z : ℕ∞)*((6:ℕ):ℕ∞))
      rw [← ENat.coe_mul,← ENat.coe_mul,← ENat.coe_add,← ENat.coe_add,ENat.coe_lt_coe]; omega
  · have hne : i ≠ Finsupp.single t n := by intro h; apply hx; simp [h]
    simp [hne,zero_pow hx]

/-- On the actual section, the first four coefficients read precisely
the pure t coefficients: no other monomial can contribute. -/
theorem section_coeff_low [CharZero K] (c : K) (n : ℕ) (hn : n<4) (f : S K) :
    PowerSeries.coeff n (singSection c f) = MvPowerSeries.coeff (Finsupp.single t n) f := by
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.substAlgHom (section_canSubst c) f) = _
  rw [MvPowerSeries.substAlgHom_apply,MvPowerSeries.coeff_subst (section_canSubst c)]
  change finsum (fun i : Exp => MvPowerSeries.coeff i f •
    PowerSeries.coeff n (i.prod fun u d => (sectionVars c u)^d)) = _
  rw [finsum_eq_single _ (Finsupp.single t n)]
  · rw [section_monomial_coeff_low c _ n hn,if_pos rfl,smul_eq_mul,mul_one]
  · intro i hi
    rw [section_monomial_coeff_low c i n hn,if_neg hi,smul_zero]

/-- If restriction to the singular section has order at least four,
the series has no term of weight below four. For the application the
series is the arbitrary change of Y. -/
theorem section_order_four_implies_weight_four [CharZero K] (c : K) {f : S K}
    (h : 4 ≤ (singSection c f).order) : f ∈ W 4 := by
  intro i hi
  have hw : i t + 4*i y + 6*i z + 8*i x < 4 := by simpa [wt,weight,readExp] using hi
  have hY : i y=0 := by omega
  have hZ : i z=0 := by omega
  have hX : i x=0 := by omega
  have ht : i t<4 := by omega
  have h0 : PowerSeries.coeff (i t) (singSection c f) = 0 := by
    apply PowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast ht) h
  rw [section_coeff_low c (i t) ht,← pure_t_exponent i hY hZ hX] at h0
  exact h0

end Singular
end HigherReconstruction.D5Contact.Formal


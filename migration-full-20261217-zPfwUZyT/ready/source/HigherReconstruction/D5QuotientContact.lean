import HigherReconstruction.D5QuotientTangent
import HigherReconstruction.D5OrdinarySeparation
import HigherReconstruction.D5OrdinaryContactJets

/-!
# Pairwise distinct actual hypersurface quotients

The ordinary contact proof uses only the two inverse identities on the
linear jets. These are proved from the genuine quotient isomorphism
in the preceding module, so no unused infinite formal inverse is assumed.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace QuotientContact

open V QuotientLift QuotientTangent OrdinaryProjection OrdinaryLeading OrdinaryContactJets
open MvPowerSeries (X C constantCoeff)
open Singular (subAt ordinary linearJet linear_coeff_subAt)
variable {K : Type*} [Field K]
local notation "m" => ordinary K
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192

theorem linear_congr_m2 {f g : S K} (h : f-g ∈ m^2) (j : V) :
    linearCoefficient f j = linearCoefficient g j := by
  apply sub_eq_zero.mp
  change MvPowerSeries.coeff (Finsupp.single j 1) f - MvPowerSeries.coeff (Finsupp.single j 1) g=0
  rw [← map_sub]
  apply MvPowerSeries.coeff_of_lt_order
  simp only [Finsupp.degree_single,Nat.cast_one]
  exact (by decide : (1:ℕ∞)<2).trans_le (OrdinaryFamilyJet.order_ordinary h)

theorem leftJet_from_tangent (a b : V→S K)
    (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (h : ∀ j, subAt b hb (subAt a ha (X j))-X j ∈ m^2) :
    Singular.leftInvertibleJet (subAt a ha) := by
  refine ⟨fun i j => linearCoefficient (b j) i,?_⟩
  intro i j
  have he := linear_congr_m2 (h j) i
  unfold linearCoefficient at he
  rw [linear_coeff_subAt,MvPowerSeries.coeff_X] at he
  simpa only [linearCoefficient,linearJet,Finsupp.single_left_inj (one_ne_zero : (1:ℕ)≠0),eq_comm]
    using he

theorem diagonal_from_tangent {u₀ : K} (hu₀ : u₀≠0)
    (a b : V→S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (h : subAt a ha (subAt b hb 𝕋)-𝕋 ∈ m^2)
    (quad : MvPolynomial.C u₀ * (lin4 (linearCoefficient (subAt a ha 𝕏)))^2 =
      MvPolynomial.X x^2)
    (cubic : MvPolynomial.C u₀ * lin3 (linearCoefficient (subAt a ha 𝕐)) *
        (lin3 (linearCoefficient (subAt a ha ℤz)))^2 =
      MvPolynomial.X y * MvPolynomial.X z^2) :
    ∀ j, linearJet (subAt a ha) j j ≠ 0 := by
  obtain ⟨xt,_,_,xx⟩ := square_constraints hu₀ quad
  obtain ⟨yt,_,yy,zt,_,zz⟩ := cubic_constraints hu₀ cubic
  intro j
  cases j
  · intro ht
    have h0 (i : V) : MvPowerSeries.coeff (Finsupp.single t 1) (a i)=0 := by
      rw [← Singular.subAt_X a ha i]
      change linearJet (subAt a ha) t i = 0
      cases i
      · exact ht
      · exact yt
      · exact zt
      · exact xt
    have he := linear_congr_m2 h t
    unfold linearCoefficient at he
    rw [linear_coeff_subAt,MvPowerSeries.coeff_X] at he
    simp [h0] at he
  · exact yy
  · exact zz
  · exact xx

theorem diagonal_of_tangent_contact [CharZero K] {u : S K} (hu : IsUnit u)
    (a b : V→S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (hRight : subAt a ha (subAt b hb 𝕋)-𝕋 ∈ m^2)
    {c c' : K} (he : u*subAt a ha (H_c c)-H_c c' ∈ m^23) :
    ∀ j, linearJet (subAt a ha) j j ≠ 0 := by
  let φ := subAt a ha
  have hφ : OrdinaryPreserving φ := by
    intro f hf
    have h : f ∈ m^1 := by simpa only [pow_one] using hf
    simpa only [pow_one] using subAt_preserves a ha 1 h
  have hκ : OrdinaryPreserving (killX (K:=K)) := by
    intro f hf
    have h : f ∈ m^1 := by simpa only [pow_one] using hf
    simpa only [pow_one] using killX_preserves 1 h
  have hl (j : V) : φ (X j) - linearApprox (φ (X j)) ∈ m^2 := by
    apply linear_remainder
    simpa only [φ,Singular.subAt_X] using ha j
  have hq := quadratic_contact_reduction hφ (unit_remainder u) (hl x) he
  have quad := quad_from_mem (constantCoeff u) (φ 𝕏) hq
  obtain ⟨xt,xy,xz,_⟩ := square_constraints (unit_constant_ne_zero hu) quad
  have hxp : linearApprox (φ 𝕏) = C (linearCoefficient (φ 𝕏) x) * 𝕏 := by
    unfold linearApprox linearPoly
    rw [lin4_only_x xt xy xz,MvPolynomial.coe_mul,MvPolynomial.coe_C,MvPolynomial.coe_X]
  have hx : φ 𝕏 - C (linearCoefficient (φ 𝕏) x) * 𝕏 ∈ m^2 := by
    rw [← hxp]
    exact hl x
  have hc := cubic_contact_reduction hφ hκ
    (by simp) (by simp) (by simp) (unit_remainder u) hx (hl y) (hl z) he
  have cubic := cubic_from_mem (constantCoeff u) (φ 𝕐) (φ ℤz) hc
  exact diagonal_from_tangent (unit_constant_ne_zero hu) a b ha hb hRight quad cubic

theorem distinguish_of_tangent_inverse [CharZero K] {u : S K} (hu : IsUnit u)
    (a b : V→S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (inverse_left : ∀ j, subAt b hb (subAt a ha (X j))-X j ∈ m^2)
    (inverse_right : subAt a ha (subAt b hb 𝕋)-𝕋 ∈ m^2)
    {c c' : K} (he : u*subAt a ha (H_c c)-H_c c' ∈ m^23) : c=c' := by
  let φ := subAt a ha
  have hd := diagonal_of_tangent_contact hu a b ha hb inverse_right he
  have h0 : constantCoeff (φ 𝕋)=0 := by
    change constantCoeff (subAt a ha 𝕋)=0
    rw [Singular.subAt_X]
    exact ha t
  have ht := WeightCancellation.t_weight_of_constant_zero h0
  have hy := Singular.Y_weight_four_of_contact hu (leftJet_from_tangent a b ha hb inverse_left)
    (Singular.barred_t_order_one φ c' h0 (hd t)) he
  have hz : φ ℤz ∉ W 7 := WeightCancellation.not_above_coordinate_weight φ z (hd z)
  have hx : φ 𝕏 ∉ W 9 := WeightCancellation.not_above_coordinate_weight φ x (hd x)
  obtain ⟨hZ,hX⟩ := WeightCancellation.coordinate_weights_of_contact hu φ (hd y) ht
    (WeightCancellation.yForm_actual hy) hz hx he
  have hw : Leading.Preserves φ := by
    apply Singular.preserves_of_coordinate_weights
    intro j
    rw [← Singular.subAt_X a ha j]
    cases j
    · exact ht
    · exact hy
    · exact hZ
    · exact hX
  exact Leading.distinguish_filtered hu (OrdinarySeparation.triangularInput_of_preserves u φ hw)
    hw (Singular.ordinary_pow_le_weight 23 he)

/-- The literal K-algebra quotients S/(H_c) are pairwise distinct.
There is no ambient contact equivalence or formal inverse among the inputs. -/
theorem distinguish_hypersurface_quotients [CharZero K] {c c' : K}
    (e : HypQuot (H_c c) ≃ₐ[K] HypQuot (H_c c')) : c=c' := by
  obtain ⟨a,b,ha,hb,al,bl,⟨v,hv⟩,_⟩ := H_c_quotient_lifts e
  obtain ⟨hl,hr⟩ := inverse_tangent (H_c_in_m2 c) (H_c_in_m2 c') e a b ha hb al bl
  have hu := equation_multiplier_unit hl hv
  obtain ⟨U,rfl⟩ := hu
  have he : (↑U⁻¹ : S K)*subAt a ha (H_c c) - H_c c' ∈ m^23 := by
    rw [←hv,←mul_assoc,Units.inv_mul,one_mul,sub_self]
    exact Ideal.zero_mem _
  exact distinguish_of_tangent_inverse (U⁻¹).isUnit a b ha hb hl (hr t) he

end QuotientContact
end HigherReconstruction.D5Contact.Formal


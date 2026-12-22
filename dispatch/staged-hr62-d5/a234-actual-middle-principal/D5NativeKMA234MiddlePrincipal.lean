import D5GeoKMAdjacent34ResidualOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
The actual central triple overlap A₂,A₃,A₄, on the existing adjacent
principal opens. The A₂–A₃ reverse map and A₃–A₄ forward map each pull
the extra middle-chart condition back to D(ℓ₃). The denominators on the
extremes are q₂ℓ₃ and p₄ℓ₃, not the full Cartan product Pᵥ.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry TopologicalSpace
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a234SecondRing : CommRing (Adjacent c i) :=
  Ideal.Quotient.commRing (adjacentIdeal c i)
local instance a234SecondSelf : Module (Adjacent c i) (Adjacent c i) :=
  @Semiring.toModule (Adjacent c i) (Ideal.Quotient.semiring (adjacentIdeal c i))
local instance a234SecondAction : DistribMulAction (Adjacent c i) (Adjacent c i) :=
  (a234SecondSelf c i).toDistribMulAction
local instance a234ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance a234ThirdSelf : Module (ThirdPivot c i) (ThirdPivot c i) :=
  @Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))
local instance a234ThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (a234ThirdSelf c i).toDistribMulAction
local instance a234FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a234FourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a234FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a234FourthSelf c i).toDistribMulAction

private theorem a234_unit_open {B : Type u} [CommRing B] (a b : B) (h : a * b = 1) :
    PrimeSpectrum.basicOpen a = ⊤ := by
  apply top_unique
  calc
    ⊤ = PrimeSpectrum.basicOpen (1 : B) := PrimeSpectrum.basicOpen_one.symm
    _ = PrimeSpectrum.basicOpen a ⊓ PrimeSpectrum.basicOpen b := by
      rw [← PrimeSpectrum.basicOpen_mul, h]
    _ ≤ _ := inf_le_left

/-- The open needed to reach the fourth chart from the A₂–A₃ overlap. -/
theorem actual_a234_left_middle :
    (Spec.map (CommRingCat.ofHom (adjacent23ReverseHom c i))) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (three23Open c i (thirdPivotQ c i)) =
      PrimeSpectrum.basicOpen (two23Coeff c i (headFactor c i 2)) := by
  change Opens.comap (PrimeSpectrum.comap (adjacent23ReverseHom c i))
    (PrimeSpectrum.basicOpen (three23Open c i (thirdPivotQ c i))) = _
  have hq : PrimeSpectrum.basicOpen (two23Open c i (adjacentQ c i)) = ⊤ :=
    a234_unit_open _ (two23Inv c i)
      (IsLocalization.Away.mul_invSelf (S := SecondNextOpen c i) (adjacentQ c i))
  rw [PrimeSpectrum.comap_basicOpen, (actual_adjacent23_coordinates c i).2.2.2,
    PrimeSpectrum.basicOpen_mul, hq, inf_top_eq]

/-- The open needed to reach the second chart from the A₃–A₄ overlap. -/
theorem actual_a234_right_middle :
    (Spec.map (CommRingCat.ofHom (adjacent34ForwardHom c i))) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (two34Open c i (thirdPivotP c i)) =
      PrimeSpectrum.basicOpen (three34Coeff c i (headFactor c i 2)) := by
  change Opens.comap (PrimeSpectrum.comap (adjacent34ForwardHom c i))
    (PrimeSpectrum.basicOpen (two34Open c i (thirdPivotP c i))) = _
  have hp : PrimeSpectrum.basicOpen (three34Open c i (fourthPivotP c i)) = ⊤ :=
    a234_unit_open _ (three34Inv c i)
      (IsLocalization.Away.mul_invSelf (S := FourthPreviousOpen c i) (fourthPivotP c i))
  have h := (actual_adjacent34_coordinates c i).1
  change adjacent34ForwardHom c i (two34Open c i (thirdPivotP c i)) =
    three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) at h
  rw [PrimeSpectrum.comap_basicOpen, h, PrimeSpectrum.basicOpen_mul, hp, inf_top_eq]

/-- The same middle open in the original third pivot, including the exceptional region. -/
theorem actual_a234_middle_principal :
    PrimeSpectrum.basicOpen (thirdPivotP c i) ⊓ PrimeSpectrum.basicOpen (thirdPivotQ c i) =
      PrimeSpectrum.basicOpen (thirdPivotScalar c i (headFactor c i 2)) := by
  have hpq : thirdPivotP c i * thirdPivotQ c i = thirdPivotScalar c i (headFactor c i 2) := by
    apply sub_eq_zero.mp
    change thirdPivotMk c i (MvPolynomial.X false) * thirdPivotMk c i (MvPolynomial.X true) -
      thirdPivotMk c i (MvPolynomial.C (headFactor c i 2)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← PrimeSpectrum.basicOpen_mul, hpq]

#print axioms actual_a234_left_middle
#print axioms actual_a234_right_middle
#print axioms actual_a234_middle_principal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end

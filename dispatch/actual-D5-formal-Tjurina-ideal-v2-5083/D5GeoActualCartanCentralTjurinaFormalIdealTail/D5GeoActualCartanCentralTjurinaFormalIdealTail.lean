import D5GeoActualCartanCentralTjurinaFormalBoxCarrier
import Mathlib.Tactic.LinearCombination

/-! The actual formal extended Jacobian ideal contains the
discarded tails of the literal three-variable truncation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

def formalJacobianIdeal : Ideal (Formal K) := (jacobianIdeal K).map (polynomialInclusion K)

theorem formalJacobianIdeal_image_mem {p : Raw K} (h : p ∈ jacobianIdeal K) :
    polynomialInclusion K p ∈ formalJacobianIdeal K :=
  Ideal.mem_map_of_mem (polynomialInclusion K) h

variable [CharZero K]

private theorem polynomial_Z_cubed_mem : Z K ^ 3 ∈ jacobianIdeal K := by
  have h : mk K (Z K) ^ 3 = 0 := by
    calc
      _ = (mk K (Z K))^2 * mk K (Z K) := by ring
      _ = -(4 * mk K (Y K)^3) * mk K (Z K) := by rw [mk_Z_square]
      _ = 0 := by linear_combination (-(4 * mk K (Y K)^2)) * mk_YZ_zero K
  exact (Ideal.Quotient.eq_zero_iff_mem (I := jacobianIdeal K)).mp (by
    change mk K (Z K^3) = 0
    simpa only [map_pow] using h)

theorem formalJacobianIdeal_generators :
    formalJacobianIdeal K = Ideal.span
      {(MvPowerSeries.X 0 : Formal K), MvPowerSeries.X 1 * MvPowerSeries.X 2,
        MvPowerSeries.X 2 ^ 2 + 4 * MvPowerSeries.X 1 ^ 3} := by
  rw [formalJacobianIdeal, actualD5CentralJacobianIdeal_eq, normalIdeal, Ideal.map_span,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have h4 : ((4 : Raw K) : Formal K) = 4 :=
    map_ofNat (MvPolynomial.coeToMvPowerSeries.ringHom : Raw K →+* Formal K) 4
  simp [polynomialInclusion, relation, h4]

theorem formalTjurina_box_tail_mem (f : Formal K) :
    f - polynomialInclusion K (box K f) ∈ formalJacobianIdeal K := by
  let I := formalJacobianIdeal K
  have hx : X K ∈ jacobianIdeal K :=
    (Ideal.Quotient.eq_zero_iff_mem (I := jacobianIdeal K)).mp (mk_X_zero K)
  have hy : Y K ^ 4 ∈ jacobianIdeal K := by
    rw [actualD5CentralJacobianIdeal_eq]
    exact y_four_mem_normal K
  have hx' : (MvPowerSeries.X 0 : Formal K)^1 ∈ I := by
    simpa [I, polynomialInclusion] using formalJacobianIdeal_image_mem K hx
  have hy' : (MvPowerSeries.X 1 : Formal K)^4 ∈ I := by
    simpa [I, polynomialInclusion] using formalJacobianIdeal_image_mem K hy
  have hz' : (MvPowerSeries.X 2 : Formal K)^3 ∈ I := by
    simpa [I, polynomialInclusion] using formalJacobianIdeal_image_mem K (polynomial_Z_cubed_mem K)
  rw [polynomialInclusion_box_eq_filters]
  let f0 := formalAxisLow 0 0 f
  let f1 := formalAxisLow 1 3 f0
  let f2 := formalAxisLow 2 2 f1
  change f - f2 ∈ I
  have h0 : f - f0 ∈ I := by
    change f - formalAxisLow 0 0 f ∈ I
    rw [formalAxisCut_deviation]
    exact I.mul_mem_right _ hx'
  have h1 : f0 - f1 ∈ I := by
    change f0 - formalAxisLow 1 3 f0 ∈ I
    rw [formalAxisCut_deviation]
    exact I.mul_mem_right _ hy'
  have h2 : f1 - f2 ∈ I := by
    change f1 - formalAxisLow 2 2 f1 ∈ I
    rw [formalAxisCut_deviation]
    exact I.mul_mem_right _ hz'
  rw [show f - f2 = (f - f0) + (f0 - f1) + (f1 - f2) by ring]
  exact I.add_mem (I.add_mem h0 h1) h2

#print axioms formalJacobianIdeal_generators
#print axioms formalTjurina_box_tail_mem
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina

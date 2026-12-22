import D5GeoKMOriginalFirstVCompletedWireCoordinates
import D5GeoKMWireSideBaseChange

/-! Transport each of the four literal wire coefficients through the
actual two-step arc/completion map. They give exactly the old formal
side used by VChart, over the same Local.BaseRing and same marks. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalCompletedChartPushoutOverWire
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalVCompleteCoeff : Coeff K →+* Local.BaseRing c :=
  (originalVCompleteRead c i).comp MvPolynomial.C

private theorem originalVCompleteCoeff_z :
    originalVCompleteCoeff c i (z K) = originalVCompletedZ c :=
  originalVCompleteRead_Z c i

theorem originalVCompleteCoeff_sigma (n : ℕ) :
    originalVCompleteCoeff c i (sigma K n) = elementary (c := c) (originalVCompletedRoots c) n := by
  simp only [sigma, elementary, map_sum, map_prod, originalVCompleteCoeff, RingHom.comp_apply,
    originalVCompleteRead_root]

private theorem originalVCompleted_sigma5 :
    elementary (c := c) (originalVCompletedRoots c) 5 = Weyl.orbitProduct (originalVCompletedRoots c) := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 5 = {(Finset.univ : Finset (Fin 5))} := by decide
  rw [elementary, h, Finset.sum_singleton]
  simp only [Weyl.orbitProduct, Fin.prod_univ_five, mul_assoc]

private theorem originalVCompleteRead_p :
    originalVCompleteRead c i (MvPolynomial.C (p K)) =
      originalVCompletedZ c ^ 2 - elementary (c := c) (originalVCompletedRoots c) 2 * originalVCompletedZ c +
        elementary (c := c) (originalVCompletedRoots c) 4 := by
  change originalVCompleteCoeff c i (p K) = _
  rw [p, map_add, map_sub, map_mul, map_pow, originalVCompleteCoeff_z, originalVCompleteCoeff_sigma,
    originalVCompleteCoeff_sigma]

private theorem originalVCompleteRead_s :
    originalVCompleteRead c i (MvPolynomial.C (s K)) =
      elementary (c := c) (originalVCompletedRoots c) 1 * originalVCompletedZ c -
        elementary (c := c) (originalVCompletedRoots c) 3 := by
  change originalVCompleteCoeff c i (s K) = _
  rw [s, map_sub, map_mul, originalVCompleteCoeff_z, originalVCompleteCoeff_sigma, originalVCompleteCoeff_sigma]

private theorem originalVCompleteRead_twiceSigma5 :
    originalVCompleteRead c i (MvPolynomial.C (2 * sigma K 5)) =
      2 * Weyl.orbitProduct (originalVCompletedRoots c) := by
  change originalVCompleteCoeff c i (2 * sigma K 5) = _
  rw [map_mul, map_ofNat, originalVCompleteCoeff_sigma, originalVCompleted_sigma5]

theorem originalVCompleteRead_A :
    originalVCompleteRead c i (rawA K) = (actual c i).a := by
  unfold rawA
  rw [map_sub, originalVCompleteRead_X, originalVCompleteRead_p]
  rfl

theorem originalVCompleteRead_B :
    originalVCompleteRead c i (rawB K) = (actual c i).b := by
  unfold rawB
  rw [map_sub, originalVCompleteRead_Y, originalVCompleteRead_s]
  rfl

theorem originalVCompleteRead_C :
    originalVCompleteRead c i (rawC K) = (actual c i).c := by
  unfold rawC
  rw [map_add, originalVCompleteRead_X, originalVCompleteRead_p]
  rfl

theorem originalVCompleteRead_D :
    originalVCompleteRead c i (rawD K) = (actual c i).e := by
  unfold rawD
  rw [map_add, map_mul, originalVCompleteRead_Z, map_add, originalVCompleteRead_Y, originalVCompleteRead_s,
    originalVCompleteRead_twiceSigma5]
  rfl

theorem originalVCompletedSide_eq_actual :
    mapSide (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2) = actual c i := by
  change Side.mk (originalVCompleteRead c i (rawA K)) (originalVCompleteRead c i (rawB K))
    (originalVCompleteRead c i (rawC K)) (originalVCompleteRead c i (rawD K)) = _
  rw [originalVCompleteRead_A, originalVCompleteRead_B, originalVCompleteRead_C, originalVCompleteRead_D]
  cases actual c i
  rfl

#print axioms originalVCompleteCoeff_sigma
#print axioms originalVCompleteRead_A
#print axioms originalVCompleteRead_B
#print axioms originalVCompleteRead_C
#print axioms originalVCompleteRead_D
#print axioms originalVCompletedSide_eq_actual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide

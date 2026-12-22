import D5ActualOriginalOldWirePolarisationCoordinateSections

/-! The two literal homogeneous sections of the positive factor
have left-frame coefficients (1,t) and right-frame coefficients
(t⁻¹,1). Their exact old overlap compatibility uses multiplication
by t from right to left, not a replacement line or an ample axiom. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance oldWirePolarHomogeneousRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)
local notation "S" => HROriginalWireBase.Surface K
local notation "Γ₀" X => Scheme.Γ.obj (op X)

def originalOldWirePolarisationTransition (j : Option (Fin 4)) :
    (Γ₀ (OriginalOldWirePolarisationOverlap K j))ˣ where
  val := originalOldWirePolarisationOverlapScalar K j (lineCommonRead S (lineX S))
  inv := originalOldWirePolarisationOverlapScalar K j (lineCommonInv S)
  val_inv := by rw [← map_mul, lineCommon_mul_inv, map_one]
  inv_val := by rw [mul_comm, ← map_mul, lineCommon_mul_inv, map_one]

def originalOldWirePolarisationHomogeneousCoefficient (j : Option (Fin 4))
    (b h : Bool) : Γ₀ (OriginalOldWirePolarisationChart K j b) :=
  if b = h then 1 else originalOldWirePolarisationChartCoordinate K j b

theorem originalOldWirePolarisationHomogeneousPair_compatible (j : Option (Fin 4)) (h : Bool) :
    (originalOldWirePolarisationOverlapToChart K j false).appTop.hom
        (originalOldWirePolarisationHomogeneousCoefficient K j false h) =
      (originalOldWirePolarisationTransition K j).val *
        (originalOldWirePolarisationOverlapToChart K j true).appTop.hom
          (originalOldWirePolarisationHomogeneousCoefficient K j true h) := by
  cases h
  · simpa only [originalOldWirePolarisationHomogeneousCoefficient, if_pos rfl,
      if_neg Bool.true_ne_false, map_one, originalOldWirePolarisationChartCoordinate_toOverlap] using
      (originalOldWirePolarisationTransition K j).val_inv.symm
  · simp only [originalOldWirePolarisationHomogeneousCoefficient, if_neg Bool.false_ne_true,
      if_pos rfl, map_one, mul_one]
    exact originalOldWirePolarisationChartCoordinate_toOverlap K j false

theorem originalOldWirePolarisationHomogeneousPair_unit (j : Option (Fin 4)) (b : Bool) :
    originalOldWirePolarisationHomogeneousCoefficient K j b b = 1 := if_pos rfl

#print axioms originalOldWirePolarisationTransition
#print axioms originalOldWirePolarisationHomogeneousPair_compatible
#print axioms originalOldWirePolarisationHomogeneousPair_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

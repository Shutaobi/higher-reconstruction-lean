import HROriginalKMOriginalCompletedChartPushoutOverWire
import HigherReconstruction.D5GeoClosedPoint

/-! The actual closed residue map on the original wire target reads
all three wire variables and the five original roots as zero, while
preserving K. This is the closed point, not the whole time-zero surface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K]

def originalWireGround : K →+* HROriginalWireBase.Surface K :=
  (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)).comp (MvPolynomial.C.comp MvPolynomial.C)

def originalWireOriginMark : Sum Bool (Option (Fin 5)) → HROriginalWireBase.Surface K
  | .inl j => Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (MvPolynomial.X j)
  | .inr j => Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (MvPolynomial.X j))

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def originalWireClosedScalar : HROriginalWireBase.Surface K →+* K :=
  (residue c).comp (wireToActualCompletedTarget c i hi)

private def completedClosedPolyEval : Poly K →+* K :=
  ((residue c).comp (morphism c)).comp (Ideal.Quotient.mk (equation c))

private theorem completedClosedPolyEval_C (u₀ : Base K) :
    completedClosedPolyEval K c (MvPolynomial.C u₀) = PowerSeries.constantCoeff u₀ := by
  change residue c (morphism c (Ideal.Quotient.mk (equation c) (MvPolynomial.C u₀))) = _
  rw [morphism_disk, residue_mk, Section.axis_const]

private theorem completedClosedPolyEval_X (j : Coord) : completedClosedPolyEval K c (MvPolynomial.X j) = 0 := by
  change residue c (morphism c (Ideal.Quotient.mk (equation c) (MvPolynomial.X j))) = 0
  rw [morphism_mk, residue_mk, embed_X, MvPowerSeries.constantCoeff_X]

theorem originalWireClosedScalar_mk (a : HROriginalWireBase.Raw K) :
    originalWireClosedScalar K c i hi (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) a) =
      completedClosedPolyEval K c (wireArcRaw c i a) := by
  change residue c (morphism c (wireToAffineArc c i hi (Ideal.Quotient.mk _ a))) =
    residue c (morphism c (Ideal.Quotient.mk _ (wireArcRaw c i a)))
  rw [wireToAffineArc_mk]

theorem originalWireClosedScalar_ground (a : K) :
    originalWireClosedScalar K c i hi (originalWireGround K a) = a := by
  change originalWireClosedScalar K c i hi (Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.C a))) = a
  rw [originalWireClosedScalar_mk, wireArcRaw_C]
  have h : wireArcCoeff c (MvPolynomial.C a) = MvPolynomial.C (PowerSeries.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [h, completedClosedPolyEval_C, PowerSeries.constantCoeff_C]

omit [CharZero K] in
private theorem originalDiskRoot_constant_zero (j : Fin 5) :
    PowerSeries.constantCoeff (diskArc c j) = 0 := by
  fin_cases j <;> exact rootCore_const_zero _ _ _ _ _ _ _ PowerSeries.constantCoeff_X

theorem originalWireClosedScalar_mark (a : Sum Bool (Option (Fin 5))) :
    originalWireClosedScalar K c i hi (originalWireOriginMark K a) = 0 := by
  cases a with
  | inl j =>
    cases j
    · change originalWireClosedScalar K c i hi (Ideal.Quotient.mk _ (HROriginalWireBase.x K)) = 0
      rw [originalWireClosedScalar_mk, wireArcRaw_X, map_mul, completedClosedPolyEval_X, mul_zero]
    · change originalWireClosedScalar K c i hi (Ideal.Quotient.mk _ (HROriginalWireBase.y K)) = 0
      rw [originalWireClosedScalar_mk, wireArcRaw_Y, map_neg, completedClosedPolyEval_X, neg_zero]
  | inr j =>
    cases j with
    | none =>
      change originalWireClosedScalar K c i hi (Ideal.Quotient.mk _ (MvPolynomial.C (HROriginalWireBase.z K))) = 0
      rw [originalWireClosedScalar_mk, wireArcRaw_C, wireArcCoeff_z, map_neg, completedClosedPolyEval_X, neg_zero]
    | some j =>
      change originalWireClosedScalar K c i hi (Ideal.Quotient.mk _ (MvPolynomial.C (HROriginalWireBase.root K j))) = 0
      rw [originalWireClosedScalar_mk, wireArcRaw_C, wireArcCoeff_root, wireArcMarks, completedClosedPolyEval_C]
      exact originalDiskRoot_constant_zero K c j

#print axioms originalWireClosedScalar_mk
#print axioms originalWireClosedScalar_ground
#print axioms originalWireClosedScalar_mark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin

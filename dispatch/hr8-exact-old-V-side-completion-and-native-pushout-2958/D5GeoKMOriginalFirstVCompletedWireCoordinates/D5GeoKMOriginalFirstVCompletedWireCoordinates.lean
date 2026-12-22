import D5GeoKMOriginalFirstVWireSide
import HROriginalKMOriginalCompletedChartPushoutOverWire
import Mathlib.Tactic.FinCases

/-! Read the actual completed original wire target on the unchanged
three normalized coordinates and the five ordered Weyl roots. The
coefficients land in Local.BaseRing c, not in an alternative model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open HROriginalWireBase
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalVCompleteRead : Raw K →+* Local.BaseRing c :=
  (wireToActualCompletedTarget c i.1 i.2).comp (Ideal.Quotient.mk (EquationIdeal K))

def originalVCompletedX : Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C i.1 * MvPowerSeries.X V.x)
def originalVCompletedY : Local.BaseRing c :=
  -(Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.z))
def originalVCompletedZ : Local.BaseRing c :=
  -(Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.y))
def originalVCompletedRoots (j : Fin 5) : Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c) (Weyl.surfaceArc c j)

theorem originalVCompleteRead_X :
    originalVCompleteRead c i (x K) = originalVCompletedX c i := by
  change (morphism c) ((wireToAffineArc c i.1 i.2)
    (Ideal.Quotient.mk (EquationIdeal K) (x K))) = _
  rw [wireToAffineArc_mk, wireArcRaw_X, morphism_mk]
  simp only [wireArcI, map_mul, embed_C, embed_X, originalVCompletedX]
  change (Ideal.Quotient.mk (Local.equation c)) (Section.axis (PowerSeries.C i.1)) *
      (Ideal.Quotient.mk (Local.equation c)) (MvPowerSeries.X V.x) =
    (Ideal.Quotient.mk (Local.equation c)) (MvPowerSeries.C i.1) *
      (Ideal.Quotient.mk (Local.equation c)) (MvPowerSeries.X V.x)
  rw [Section.axis_C]

theorem originalVCompleteRead_Y :
    originalVCompleteRead c i (y K) = originalVCompletedY c := by
  change (morphism c) ((wireToAffineArc c i.1 i.2)
    (Ideal.Quotient.mk (EquationIdeal K) (y K))) = _
  rw [wireToAffineArc_mk, wireArcRaw_Y, morphism_mk]
  simp only [map_neg, embed_X, originalVCompletedY]
  rfl

theorem originalVCompleteRead_Z :
    originalVCompleteRead c i (MvPolynomial.C (z K)) = originalVCompletedZ c := by
  change (morphism c) ((wireToAffineArc c i.1 i.2)
    (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (z K)))) = _
  rw [wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff_z, morphism_mk]
  simp only [map_neg, embed_X, originalVCompletedZ]
  rfl

omit [CharZero K] in
private theorem originalV_axisMarked (j : Fin 5) :
    Section.axis (Weyl.diskArc c j) = Weyl.surfaceArc c j := by
  fin_cases j
  · exact Section.axis_root c 1 (-1) 2 3 4
  · exact Section.axis_root c (-1) 1 2 3 4
  · exact Section.axis_root c 2 1 (-1) 3 4
  · exact Section.axis_root c 3 1 (-1) 2 4
  · exact Section.axis_root c 4 1 (-1) 2 3

theorem originalVCompleteRead_root (j : Fin 5) :
    originalVCompleteRead c i (MvPolynomial.C (root K j)) = originalVCompletedRoots c j := by
  change (morphism c) ((wireToAffineArc c i.1 i.2)
    (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (root K j)))) = _
  rw [wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff_root, wireArcMarks, morphism_disk,
    originalV_axisMarked]
  rfl

#print axioms originalVCompleteRead_X
#print axioms originalVCompleteRead_Y
#print axioms originalVCompleteRead_Z
#print axioms originalVCompleteRead_root
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide

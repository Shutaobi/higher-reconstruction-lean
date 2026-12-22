import HigherReconstruction.DiagonalTargetSplit
import HigherReconstruction.DiagonalOrdinaryOrigin
import HigherReconstruction.DiagonalCreationExact

/-!
# The actual closed-point factorization as a graded probe
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

open FormalDiagonalSubstitution CompletedDiagonalOperators CompletedDiagonalSpecialization
  CompletedDiagonalFormal DiagonalOrdinary DiagonalMixed DiagonalExterior ExteriorFiniteBasis
  DiagonalResidue DiagonalEnd
variable [Fintype I] {F : P k I} {b : I → P k I} (hb : Splits F b)

def curvature (F : P k I) : Periodic (R k I) := AddMonoidAlgebra.single 1 F

abbrev Space (k I : Type*) [Field k] := Ext (Target k I) (I → Target k I)

def pointObject (hb : Splits F b) : Object (R k I) (Target k I) (Space k I) (curvature F) where
  part := vectors (exteriorPiBasis (Target k I) I) (len I)
  D := D b
  homogeneous := degree_on_vectors _ _ (D_degree b)
  square x := (DFunLike.congr_fun (D_square b hb) x).trans (scalar_apply _ _)

def point (hb : Splits F b) : Probe (R k I) (curvature F) where
  space := Space k I
  obj := pointObject hb
  frame := {idx:= Leg I,b:=exteriorPiBasis (Target k I) I,w:=len I,grade:=fun _ => rfl}

theorem point_minimal (h : ∀ i, constantCoeff (b i) = 0) : Minimal (point hb) := by
  let V := point hb
  apply (mem_cut ((homBasis V.frame V.frame).basis 1) Finset.univ 0 (differential V)).mpr
  intro ij
  change ((homBasis V.frame V.frame).basis 1).repr (differential V) ij ∈ _
  rw [hom_repr,zero_box]
  change constantCoeff (coeffs (D b) ij.val.1 ij.val.2
    (DiagonalRect.numerator V.frame.w V.frame.w 1 ij.val / 2)) = 0
  rw [← origin_coeff,← small_entry,small_D h]
  simp [coeffs]

#print axioms pointObject
#print axioms point_minimal
end HigherReconstruction.PointRecovery
end

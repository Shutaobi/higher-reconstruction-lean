import HROriginalKMClosedVSpecializationRatio
import HROriginalKMClosedOriginalSymmetrics
import HROriginalKMClosedWireOriginKernel
import HROriginalKMOriginalResidualOffWireReads
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The remaining three equations in the literal closed wire fibre
come from its actual marked contraction. The X hat equation is
redundant (not a new free parameter), and the two equations keep
their multiplicities. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open HROriginalResidualOffWireReads HROriginalKMClosedWireOrigin HROriginalWireBase
universe u
variable (K : Type u) [Field K] (r : Fin 5)

def closedVOldRead : OldVChart K →+* ClosedVPivotPoly K :=
  (closedVPivotSpecialize K r).comp (oldToResidual K r)

def closedVWireRead : HROriginalWireBase.Surface K →+* ClosedVPivotPoly K :=
  (closedVPivotSpecialize K r).comp (originalPivotSurfaceScalar K r)

theorem closedVWireRead_root (j : Fin 5) :
    closedVWireRead K r (originalWireOriginMark K (.inr (some j))) = 0 := by
  change closedVPivotSpecialize K r (oldToResidual K r
    (residualWireRead K (originalWireRootMark K j))) = 0
  rw [residualWire_root_read, oldToResidual_C]
  exact closedVPivotSpecialize_b K r j

theorem closedVWire_root_beforeSpecialize (j : Fin 5) :
    originalPivotSurfaceScalar K r (originalWireOriginMark K (.inr (some j))) = closedVb K r j := by
  change oldToResidual K r (residualWireRead K (originalWireRootMark K j)) = _
  rw [residualWire_root_read, oldToResidual_C]
  rfl

theorem closedVOldRead_v : closedVOldRead K r (originalOldVU K) = closedVv K := by
  change closedVPivotSpecialize K r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) = _
  rw [oldToResidual_C]
  exact closedVPivotSpecialize_v K r

theorem closedVOldRead_z :
    closedVOldRead K r (originalOldVZ K) = closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2 := by
  change closedVOldRead K r (oldVY K - originalOldVU K ^ 2) = _
  have h : closedVOldRead K r (oldVY K) = closedVq K * closedVv K ^ (4-r.val) := by
    change closedVPivotSpecialize K r (oldToResidual K r (oldVY K)) = _
    rw [oldToResidual_Y, closedVPivotSpecialize_oldY]
  rw [map_sub, map_pow, closedVOldRead_v, h]

private theorem closedVOldSigma (n : ℕ) (hn : 0 < n) :
    closedVOldRead K r (originalOldVParamRead K (oldUSigma K n)) = 0 := by
  apply originalSymmetrics_map_zero ((closedVOldRead K r).comp (originalOldVParamRead K))
  · intro j
    have h : originalOldVParamRead K (oldURoot K j) = oldVCoeff K (MvPolynomial.X (some j)) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    change closedVPivotSpecialize K r (oldToResidual K r (originalOldVParamRead K (oldURoot K j))) = 0
    rw [h, oldToResidual_C]
    exact closedVPivotSpecialize_b K r j
  · exact hn

private theorem closedVFirstCoeffSigma (n : ℕ) (hn : 0 < n) :
    closedVOldRead K r (firstVBaseToOldV K (oldUSigma K n)) = 0 := by
  apply originalSymmetrics_map_zero ((closedVOldRead K r).comp (firstVBaseToOldV K))
  · intro j
    change closedVPivotSpecialize K r (oldToResidual K r (firstVBaseToOldV K (oldURoot K j))) = 0
    rw [firstVBase_read_root, oldToResidual_C]
    exact closedVPivotSpecialize_b K r j
  · exact hn

private theorem closedVOldRead_G :
    closedVOldRead K r (originalOldVG K) =
      closedVv K * (closedVOldRead K r (originalOldVZ K) - closedVv K ^ 2) := by
  simp only [originalOldVG, map_sub, map_mul, map_add, map_pow, closedVOldRead_v,
    closedVOldSigma K r 1 (by decide), closedVOldSigma K r 2 (by decide),
    closedVOldSigma K r 3 (by decide), add_zero, zero_mul, sub_zero]

private theorem closedVOldRead_S : closedVOldRead K r (firstVBaseToOldV K (oldUS K)) = 0 := by
  simp only [oldUS, map_sub, map_mul, firstVBase_read_Z,
    closedVFirstCoeffSigma K r 1 (by decide), closedVFirstCoeffSigma K r 3 (by decide),
    zero_mul, sub_self]

private theorem closedVOldRead_P :
    closedVOldRead K r (firstVBaseToOldV K (oldUP K)) = closedVOldRead K r (originalOldVZ K) ^ 2 := by
  simp only [oldUP, map_add, map_sub, map_pow, map_mul, firstVBase_read_Z,
    closedVFirstCoeffSigma K r 2 (by decide), closedVFirstCoeffSigma K r 4 (by decide),
    zero_mul, add_zero, sub_zero]

theorem closedVWireRead_Z :
    closedVWireRead K r (originalWireOriginMark K (.inr none)) =
      closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2 := by
  change closedVOldRead K r (residualWireRead K (originalWireZMark K)) = _
  rw [residualWire_Z_read, closedVOldRead_z]

theorem closedVWireRead_Y :
    closedVWireRead K r (originalWireOriginMark K (.inl true)) =
      -(2 * (closedVp K * closedVv K ^ r.val - closedVv K ^ 3)) -
        2 * closedVv K * closedVWireRead K r (originalWireOriginMark K (.inr none)) := by
  change closedVOldRead K r (residualWireRead K (originalWireYMark K)) =
    -(2 * (closedVp K * closedVv K ^ r.val - closedVv K ^ 3)) -
      2 * closedVv K * closedVOldRead K r (residualWireRead K (originalWireZMark K))
  have h : closedVOldRead K r (oldVX K) = -(2 * closedVv K ^ r.val * closedVp K) := by
    change closedVPivotSpecialize K r (oldToResidual K r (oldVX K)) = _
    rw [oldToResidual_X, closedVPivotSpecialize_oldX]
  rw [residualWire_Y_read, residualWire_Z_read, map_add, closedVOldRead_S, add_zero,
    originalOldVB, map_sub, map_mul, map_ofNat, h, closedVOldRead_G]
  ring

private theorem residualWire_X_read :
    residualWireRead K (originalWireOriginMark K (.inl false)) =
      originalOldVU K * originalOldVB K + firstVBaseToOldV K (oldUP K) := by
  change actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) (x K))) = _
  rw [HROriginalFirstVWireSide.originalVSurface_mk, rawInAmbient, x, MvPolynomial.map_X]
  change firstVProductCutToChart K (firstVProductCutRead K (firstUProdX K)) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_X]

theorem closedVWireRead_X :
    closedVWireRead K r (originalWireOriginMark K (.inl false)) =
      closedVv K * closedVWireRead K r (originalWireOriginMark K (.inl true)) +
        closedVWireRead K r (originalWireOriginMark K (.inr none)) ^ 2 := by
  change closedVOldRead K r (residualWireRead K (originalWireOriginMark K (.inl false))) =
    closedVv K * closedVOldRead K r (residualWireRead K (originalWireYMark K)) +
      closedVOldRead K r (residualWireRead K (originalWireZMark K)) ^ 2
  rw [residualWire_X_read, residualWire_Y_read, residualWire_Z_read, map_add, map_mul, map_add,
    closedVOldRead_v, closedVOldRead_P, closedVOldRead_S, add_zero]

#print axioms closedVWireRead_root
#print axioms closedVWire_root_beforeSpecialize
#print axioms closedVOldRead_v
#print axioms closedVOldRead_z
#print axioms closedVWireRead_Z
#print axioms closedVWireRead_Y
#print axioms closedVWireRead_X
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization

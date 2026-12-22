import HigherReconstruction.HHBarFoldRestore
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Every formal matrix uniquely decomposes as the sum of the u=1
images of degree 0 and degree 1, using the two complementary checkerboards. -/
open scoped Classical

theorem add_entry (x y : Plain k I) (i j : Leg I) :
    coeffs (x+y) i j = coeffs x i j + coeffs y i j := by
  rw [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]

theorem lower_entry (x : ordinary k I) (i j : Leg I) :
    coeffs (lower k I x) i j = atOne k I (coeffs x i j) := change_coeffs _ _ _ _

def join (k I : Type*) [Field k] [Fintype I] :
    Pair k I →ₗ[k] Plain k I where
  toFun t := lower k I t.1.val + lower k I t.2.val
  map_add' x y := by
    change lower k I (x.1.val+y.1.val) + lower k I (x.2.val+y.2.val) = _
    rw [map_add,map_add,add_add_add_comm]
  map_smul' a x := by
    change lower k I (a • x.1.val) + lower k I (a • x.2.val) =
      a • (lower k I x.1.val + lower k I x.2.val)
    rw [lower_scale,lower_scale,smul_add]

def unjoin (z : Plain k I) : Pair k I :=
  (⟨restore 0 z,restore_wt 0 z⟩,⟨restore 1 z,restore_wt 1 z⟩)

theorem join_unjoin (z : Plain k I) : join k I (unjoin z) = z := by
  apply coeffs_ext
  intro i j
  change coeffs (lower k I (restore 0 z)+lower k I (restore 1 z)) i j = _
  rw [add_entry,lower_entry,lower_entry,restore_coeffs,restore_coeffs,entry_lower,entry_lower]
  split <;> split <;> first | omega | exact add_zero _ | exact zero_add _

theorem unjoin_join (t : Pair k I) : unjoin (join k I t) = t := by
  have h (i j : Leg I) : coeffs (join k I t) i j =
      atOne k I (coeffs t.1.val i j) + atOne k I (coeffs t.2.val i j) := by
    change coeffs (lower k I t.1.val + lower k I t.2.val) i j = _
    rw [add_entry,lower_entry,lower_entry]
  have m (i j : Leg I) : Mono (0+len I i-len I j) (coeffs t.1.val i j) := t.1.property i j
  have n (i j : Leg I) : Mono (1+len I i-len I j) (coeffs t.2.val i j) := t.2.property i j
  apply Prod.ext <;> apply Subtype.ext <;> apply coeffs_ext <;> intro i j
  · change coeffs (restore 0 (join k I t)) i j = coeffs t.1.val i j
    rw [restore_coeffs,h,entry_sum,entry_invert (m i j),
      entry_other (p:=0+len I i-len I j) (n i j) (by omega),add_zero]
  · change coeffs (restore 1 (join k I t)) i j = coeffs t.2.val i j
    rw [restore_coeffs,h,entry_sum,entry_invert (n i j),
      entry_other (p:=1+len I i-len I j) (m i j) (by omega),zero_add]

def pairEquiv (k I : Type*) [Field k] [Fintype I] : Pair k I ≃ₗ[k] Plain k I :=
  { join k I with
    invFun := unjoin
    left_inv := unjoin_join
    right_inv := join_unjoin }

def readAt (k I : Type*) [Field k] [Fintype I] :
    Letters k (Label k I) ≃ₗ[k] Plain k I :=
  (coords k I).symm.trans (pairEquiv k I)

theorem readAt_write (hx : wt n x) : readAt k I (write n x hx) = lower k I x := by
  change join k I ((coords k I).symm (coords k I (compress n x hx))) = _
  rw [LinearEquiv.symm_apply_apply]
  unfold compress
  split
  · change lower k I (uPow k I _ • x) + lower k I 0 = _
    rw [lower_u,map_zero,add_zero]
  · change lower k I 0 + lower k I (uPow k I _ • x) = _
    rw [lower_u,map_zero,zero_add]

#print axioms pairEquiv
#print axioms readAt_write
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

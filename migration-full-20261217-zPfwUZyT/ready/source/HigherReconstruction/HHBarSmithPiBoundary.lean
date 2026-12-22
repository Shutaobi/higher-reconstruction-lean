import HigherReconstruction.HHBarSmithPiSeparate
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
/-! From vanishing of all residue entries to a genuine primitive.
First split the matrix into its two Laurent representatives. The
two derivatives have different parities, so each vanishes. We use
the established exactness argument for the actual integer model on
each piece, and then descend their primitives and conjugate back. -/
namespace SmithPi
open AxisSwap

theorem homogeneous {x : ordinary k I} (hx : wt n x)
    (h : delta (D b) x = 0) (v : small k I x = 0) :
    ∃ y : ordinary k I, wt (n-1) y ∧ delta (D b) y = x := by
  obtain ⟨n,rfl⟩ : ∃ t : ℤ, n=t+1 := ⟨n-1,by omega⟩
  let t : (ordinaryK b).X (n+1) := ⟨x,hx⟩
  have dt : (ordinaryK b).d (n+1) t = 0 := Subtype.ext h
  obtain ⟨u,hu⟩ := origin_exact t dt v
  rw [add_sub_cancel_right]
  exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

theorem plain_exact {z : Plain k I} (hz : delta (plainD b) z = 0) (h : reduce k I z = 0) :
    ∃ y : Plain k I, delta (plainD b) y = z := by
  have e : lower k I (restore 0 z) + lower k I (restore 1 z) = z := join_unjoin z
  have v : lower k I (delta (D b) (restore 0 z)) +
      lower k I (delta (D b) (restore 1 z)) = 0 := by
    rw [lower_delta,lower_delta,← map_add,e,hz]
  obtain ⟨df,dg⟩ := separate (delta_wt b (restore_wt 0 z)) (delta_wt b (restore_wt 1 z))
    (by decide) v
  obtain ⟨f,_,ef⟩ := homogeneous (restore_wt 0 z) df (restore_residue h 0)
  obtain ⟨g,_,eg⟩ := homogeneous (restore_wt 1 z) dg (restore_residue h 1)
  refine ⟨lower k I f + lower k I g,?_⟩
  rw [map_add,← lower_delta,← lower_delta,ef,eg,e]

theorem undo_swap {z : Plain k I} (h : reduce k I z = 0) :
    reduce k I ((swap k I).symm z) = 0 := by
  let T := signed (P k I) I
  change reduce k I (T.u*z*T.f) = 0
  rw [map_mul,map_mul,h,mul_zero,zero_mul]

theorem residue_exact {z : Plain k I} (hz : differential b z = 0)
    (h : reduce k I z = 0) : ∃ y, differential b y = z := by
  have e : delta (plainD b) ((swap k I).symm z) = 0 := by
    apply (swap k I).injective
    rw [swap_delta,AlgEquiv.apply_symm_apply,map_zero]
    exact hz
  obtain ⟨y,hy⟩ := plain_exact e (undo_swap h)
  refine ⟨swap k I y,?_⟩
  change delta (smithD b) (swap k I y) = z
  rw [← swap_delta,hy,AlgEquiv.apply_symm_apply]

#print axioms homogeneous
#print axioms plain_exact
#print axioms residue_exact
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

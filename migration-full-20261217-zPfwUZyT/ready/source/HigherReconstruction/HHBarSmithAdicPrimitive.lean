import HigherReconstruction.HHBarSmithAdicOrder
import HigherReconstruction.HHBarSmithAdicLinear
import HigherReconstruction.HHBarSmithAdicWedge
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
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
open HigherReconstruction.Characteristic.Point (negmul mulneg)
/-! Solve the linearized odd obstruction with the homogeneous,
even, m-adic primitive needed for an intertwiner. -/
variable [CharZero k]

theorem even_primitive (h : parity t = -t) (ht : differential (0:I → P k I) t = 0)
    (r : reduce k I t = 0) :
    ∃ z : Plain k I, differential (0:I → P k I) z = t ∧ parity z = z := by
  obtain ⟨y,hy⟩ := SmithPi.residue_exact ht r
  have e : differential (0:I → P k I) (parity y) = t := by
    have t' := congrArg parity hy
    change parity (delta (L k I) y) = parity t at t'
    rw [CompletedDiagonalOperators.delta_apply,map_sub,map_mul,map_mul,parity_twice,L_odd,
      negmul,mulneg,h] at t'
    change delta (L k I) (parity y) = _
    rw [CompletedDiagonalOperators.delta_apply,parity_twice]
    apply neg_injective
    rw [← t']
    abel
  refine ⟨(2 : k)⁻¹ • (y + parity y),?_,?_⟩
  · rw [map_smul,map_add,hy,e,← two_smul k t,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]
  · rw [plain_smul,map_smul,map_add,parity_twice,add_comm]

theorem primitive (h : parity t = -t) (ht : differential (0:I → P k I) t = 0)
    (r : cut (1+n) t = t) : ∃ z : Plain k I, parity z = z ∧ High n z ∧ L k I*z-z*L k I=t := by
  have h₁ : High 1 t := by
    rw [← r]
    exact (High.of_cut _ _).mono (by omega)
  obtain ⟨y,hy,hp⟩ := even_primitive h ht h₁.origin
  refine ⟨cut n y,by rw [← cut_parity,hp],High.of_cut _ _,?_⟩
  change delta (L k I) y = t at hy
  have e := cut_delta (homogeneous_L (k:=k) (I:=I)) n y
  rw [hy,r,CompletedDiagonalOperators.delta_apply,← cut_parity,hp] at e
  exact e.symm

#print axioms even_primitive
#print axioms primitive
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

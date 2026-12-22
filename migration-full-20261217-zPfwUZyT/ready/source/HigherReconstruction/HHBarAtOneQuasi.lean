import HigherReconstruction.HHBarAtOneClosed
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
/-! From quasi-isomorphism on all formal matrices (kernel and image,
for a minimal source) to the exact unfolded integer arrow. -/
open HigherReconstruction.Characteristic.Unfold (LeftQuasi)
open HigherReconstruction.Characteristic.Unfold.Smith (adjust change_qi)
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A} {f : List A → Plain k I}

structure MatrixQuasi (b : I → P k I) (f : List A → Plain k I) : Prop where
  cycle : ∀ x, differential b (firstMatrix f x) = 0
  reflect : ∀ x y, firstMatrix f x = differential b y → x = 0
  cover : ∀ y, differential b y = 0 → ∃ x z, firstMatrix f x = y + differential b z

theorem MatrixQuasi.asLeft (q : MatrixQuasi b f) :
    LeftQuasi (coordinates f) (raw b) := by
  constructor
  · intro x
    apply (matrices k I).injective
    rw [unary_all,first_coordinates,q.cycle,map_zero]
  · intro x y e
    apply q.reflect x (matrices k I y)
    rw [← unary_all,← first_coordinates,e]
  · intro y hy
    have he : differential b (matrices k I y) = 0 := by rw [← unary_all,hy,map_zero]
    obtain ⟨x,z,hz⟩ := q.cover _ he
    refine ⟨x,(matrices k I).symm z,(matrices k I).injective ?_⟩
    rw [map_add,first_coordinates,unary_all,LinearEquiv.apply_symm_apply,hz]

structure ToKoszul (b : I → P k I) (h : A → ℤ) (m : List A → Letters k A)
    extends Direct b h m where
  quasi : MatrixQuasi b F

variable [CharZero k]
def ToKoszul.toSmithMap (u : ToKoszul b h m) : SmithMap b h m where
  f := coordinates u.F
  empty := by rw [coordinates,u.zero,map_zero]
  grade := coordinates_parity u.grade
  eq4 := (eq4_iff u.zero).mp u.signed
  qi := change_qi (raw_grade b) u.quasi.asLeft

theorem ToKoszul.coefficient (u : ToKoszul b h m) (w : List A) :
    matrices k I (u.toSmithMap.f w) = u.F w := LinearEquiv.apply_symm_apply _ _

theorem ToKoszul.native (u : ToKoszul b h m) (x : Letters k A) :
    matrices k I (unary u.toSmithMap.point.f x) = firstMatrix u.F x :=
  first_coordinates _ _

#print axioms MatrixQuasi.asLeft
#print axioms ToKoszul.toSmithMap
#print axioms ToKoszul.coefficient
#print axioms ToKoszul.native
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

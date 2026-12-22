import HigherReconstruction.HHBarCharHExtUnaryUnderlying
import HigherReconstruction.HHBarCharHExtUnaryFrames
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    (T : Frame D) (S : Frame E) (c : List T.B → Letters k S.B)
variable (L : Unary.Strict D E)

def linear : Letters k T.B ≃ₗ[k] Letters k S.B :=
  T.decode.trans (L.e.trans S.basis.repr)

theorem linear_weight (i j) (hj : j ∈ (linear T S L (Finsupp.single i 1)).support) :
    S.g j = T.g i := by
  change j ∈ (S.basis.repr (L.e (T.decode (Finsupp.single i 1)))).support at hj
  rw [T.decode_single] at hj
  have e := S.support (L.grade.mp (T.degree i)) j hj
  exact add_right_cancel e

theorem linear_count (i j) (hj : j ∈ (linear T S L (Finsupp.single i 1)).support) :
    S.e j = T.e i := by
  change j ∈ (S.basis.repr (L.e (T.decode (Finsupp.single i 1)))).support at hj
  rw [T.decode_single] at hj
  have h := L.order.mp (T.order i)
  by_contra ne
  apply Finsupp.mem_support_iff.mp hj
  change S.basis.coord j _ = 0
  rw [← S.coord j,LinearMap.comp_apply,Q.project_slice _ h,if_neg (Ne.symm ne),map_zero]

theorem linear_unit : linear T S L (Finsupp.single T.u 1) = Finsupp.single S.u 1 := by
  change S.basis.repr (L.e (T.decode _)) = _
  rw [T.decode_single,T.one,show L.e 1=1 from map_one L.toTotal.ring,←S.one,Module.Basis.repr_self]

theorem linear_back (x : Letters k S.B) :
    (linear T S L).symm x = T.basis.repr (L.e.symm (S.decode x)) := rfl

def adjusted (w : List T.B) : Letters k T.B := (linear T S L).symm (c w)

theorem adjusted_grade (gc : Graded T.g S.g c) : Graded T.g T.g (adjusted T S c L) := by
  intro w hw i hi
  have e : S.decode (c w) ∈ E.w (BarTriangular.degree T.g w+1) := by
    apply S.decoded
    intro j hj;rw [gc w hw j hj]
  have p := T.support (L.symm.grade.mp e) i hi
  exact add_right_cancel p

theorem adjusted_unit (gc : HHBarMap.Strict T.u S.u c) :
    HHBarMap.Strict T.u T.u (adjusted T S c L) := by
  constructor
  · rw [adjusted,gc.unit,←linear_unit T S L,LinearEquiv.symm_apply_apply]
  · intro w hu hw
    rw [adjusted,gc.higher w hu hw,map_zero]

#print axioms linear_count
#print axioms adjusted_grade
#print axioms adjusted_unit
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K

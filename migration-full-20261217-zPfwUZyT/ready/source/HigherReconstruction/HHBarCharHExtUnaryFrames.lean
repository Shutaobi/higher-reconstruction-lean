import HigherReconstruction.HHBarCharHExtUnaryBasis
import HigherReconstruction.HHBarCharHExtUnaryLeading
import HigherReconstruction.HHBarCharHExtUnaryLow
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
variable [CharZero k]

theorem one_ne : (1:Exterior k I) ≠ 0 := by
  intro h
  apply u_nonzero (k:=k) (I:=I)
  rw [U,h,smul_zero]

def evenFrame (k I : Type*) [Field k] [CharZero k] [Fintype I] [DecidableEq I] :
    Frame (evenWeights k I) :=
  Frame.choose _ one_ne (in_exact []) piece_one

open Clifford

theorem one_ne_odd : (1:Clifford k I) ≠ 0 := by
  intro h
  exact one_ne (congrArg Clifford.fst h)

def oddFrame (k I : Type*) [Field k] [CharZero k] [Fintype I] [DecidableEq I] :
    Frame (oddWeights k I) :=
  Frame.choose _ one_ne_odd ⟨in_exact [],Submodule.zero_mem _⟩ ⟨piece_one,Submodule.zero_mem _⟩

theorem even_bound (T : Frame (evenWeights k I)) (i : T.B) : T.e i ≤ Fintype.card I := by
  by_contra! e
  exact T.basis.ne_zero i (outside (T.order i) e)

theorem odd_bound (T : Frame (oddWeights k I)) (i : T.B) : T.e i ≤ Fintype.card I := by
  by_contra! e
  have h : T.basis i ∈ exactC k I (T.e i) := T.order i
  exact T.basis.ne_zero i (Clifford.ext (outside h.1 e) (outside h.2 e))

namespace Normal
variable {P : Layers k X} {Q' : Layers k Y} {D : Weights P} {E : Weights Q'}
    {F : Total k X Y} (N : Normal D E F) (T : Frame D)

theorem positive (i j : T.B)
    (u : T.encode N.unary (Finsupp.single i 1) j - (Finsupp.single i (1:k)) j ≠ 0) :
    T.e i < T.e j := T.positive N.unary (fun h => N.raises h) i j u

theorem homogeneous {x : X} (h : x ∈ D.w n) (hF : ∀ n z, z ∈ D.w n → F.e z ∈ E.w n) :
    N.unary x ∈ D.w n := N.toStrict.symm.grade.mp (hF n x h)

theorem on_one : N.unary 1 = 1 := by
  change N.e.symm (F.e 1) = 1
  rw [show F.e 1=1 from map_one F.ring]
  exact map_one N.toStrict.symm.toTotal.ring

end Normal

#print axioms Normal.positive
#print axioms evenFrame
#print axioms oddFrame
#print axioms even_bound
#print axioms odd_bound
end Unary
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.HHBarCharHyperPrimitive
import HigherReconstruction.HHBarCharUpperRealize
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

open Characteristic.Corner
namespace Differential
variable (d : Differential F)
abbrev ground (k I : Type*) [Field k] := algebraMap k (R k I)

def grading (b : I → P k I) (n : ℤ) :
    (ordinaryK b).X n ≃ₗ[k] (Upper.Endk (ground k I) d.object).c.X n where
  toFun x := ⟨x.val,degree_on_vectors _ _ x.property⟩
  invFun x := ⟨x.val,(vector_iff (basis k I) (len I) (basis k I) (len I) n x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graded_d (n : ℤ) (x : (ordinaryK b).X n) :
    ((Upper.Endk (ground k I) d.object).c.d n (d.grading b n x)).val =
      delta d.op x.val := by
  apply LinearMap.ext
  intro v
  change ((hom d.object.obj d.object.obj).d n (d.grading b n x)).val v=_
  rw [hom_apply,delta_apply,parity_twist _ _ x.property]
  unfold DiagonalWeights.twist
  split <;> rfl

def ordinaryIso (hb : Splits F b) :
    Iso (ordinaryAlgebra b) (Upper.Endk (ground k I) (point hb)) where
  eq := (standard hb).grading b
  d n x := Subtype.ext ((standard hb).graded_d n x)
  one := rfl
  mul _ _ _ := rfl

def twistIso [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) :
    Iso (twisted M t) (Upper.Endk (ground k I) (changed hb M t).object) where
  eq := (changed hb M t).grading b
  d n x := Subtype.ext ((changed hb M t).graded_d (b:=b) n x)
  one := rfl
  mul _ _ _ := rfl

#print axioms ordinaryIso
#print axioms twistIso
end Differential


end Hyper
end Axis
end HigherReconstruction.Characteristic.K

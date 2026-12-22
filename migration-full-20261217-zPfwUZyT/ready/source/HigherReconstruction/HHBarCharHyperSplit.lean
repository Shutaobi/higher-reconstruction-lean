import HigherReconstruction.HHBarCharHyperPrimitive
import HigherReconstruction.HHBarCharUpperRetract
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

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] (d : Differential F) (h : d.op * B.p₀ = B.p₀ * d.op)

/-- An honest graded retract of the ambient probe, specified on
operators. The second composite is literally p₀, not only its class. -/
def split : Upper.Retract (B.splitProbe d h) d.object where
  inn := ⟨inflate k w,by
    intro m z hz;rw [add_zero]
    exact (inflate_grade k w m).mpr hz⟩
  out := ⟨B.compress,by
    intro m z hz;rw [add_zero]
    exact B.compress_grade m z hz⟩
  di := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    rw [hom_apply]
    exact sub_eq_zero.mpr (B.apply_in d h z).symm
  do' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    rw [hom_apply]
    exact sub_eq_zero.mpr (B.apply_out d h z)
  back := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact B.split_out z

theorem raw_proj : (B.split d h).proj.val = B.p₀ := by
  apply LinearMap.ext
  intro x
  exact B.split_into x

def ordinarySplit (hb : Splits F b) : Upper.Retract (B.primitive hb) (point hb) :=
  B.split _ (B.standard_comm hb)

def twistedSplit [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) :
    Upper.Retract (B.primitiveTwist hb M t) (Differential.changed hb M t).object :=
  B.split _ (B.changed_comm hb M t)

theorem ordinary_proj (hb : Splits F b) :
    (B.ordinarySplit hb).proj.val = B.project (fun _ => true) :=
  B.raw_proj _ (B.standard_comm hb)

theorem twisted_proj [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) :
    (B.twistedSplit hb M t).proj.val = B.project (fun _ => true) :=
  B.raw_proj _ (B.changed_comm hb M t)

#print axioms ordinary_proj
#print axioms twisted_proj
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K

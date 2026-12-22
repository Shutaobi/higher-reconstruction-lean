import HigherReconstruction.HHBarCharHyperTwisted
import HigherReconstruction.HHBarCharHyperProject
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

open MatrixBar Characteristic.Corner

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] [CharZero k]
def reduced (ad : Adapted T b) (s : J → Bool) : Idem (MatrixBar.algebra ad) where
  e := ⟨_,B.good_project s⟩
  d := Subtype.ext (B.closed s)
  sq := Subtype.ext (B.idem s)

def ordinaryP (ad : Adapted T b) (s : J → Bool) : Idem (ordinaryAlgebra b) :=
  (B.reduced ad s).image (incl ad)

def twistedP (M : Omission T b) (a : k) (s : J → Bool) : Idem (twisted M a) :=
  (B.reduced M.ad s).image (includeTwist M a)

theorem ordinaryP_value (ad : Adapted T b) (s : J → Bool) :
    (B.ordinaryP ad s).e.val = B.project s := rfl

theorem twistedP_value (M : Omission T b) (a : k) (s : J → Bool) :
    (B.twistedP M a s).e.val = B.project s := rfl

theorem fixed (M : Omission T b) (s : J → Bool) :
    M.W.op * B.project s = B.project s * M.W.op := by
  have e := M.centrality (B.good_project s)
  rw [delta_apply,parity_twist 0 _ (B.good_project s).1] at e
  exact sub_eq_zero.mp e

def toOrdinary (ad : Adapted T b) (s : J → Bool) :
    Morphism (RingHom.id k) (B.reduced ad s).algebra (B.ordinaryP ad s).algebra :=
  (B.reduced ad s).induced (incl ad)

def toTwist (M : Omission T b) (a : k) (s : J → Bool) :
    Morphism (RingHom.id k) (B.reduced M.ad s).algebra (B.twistedP M a s).algebra :=
  (B.reduced M.ad s).induced (includeTwist M a)

theorem corner_quasi (M : Omission T b) (a : k) (s : J → Bool) :
    Quasi (B.toOrdinary M.ad s).f ∧ Quasi (B.toTwist M a s).f :=
  ⟨(B.reduced M.ad s).quasi (incl M.ad) (incl_quasi M.ad),
   (B.reduced M.ad s).quasi (includeTwist M a) (twist_quasi M a)⟩

theorem raw_corner (M : Omission T b) (a : k) (s : J → Bool)
    (x : ((B.reduced M.ad s).algebra.c.X n)) :
    ((B.toOrdinary M.ad s).f.app n x).val.val = x.val.val ∧
    ((B.toTwist M a s).f.app n x).val.val = x.val.val :=
  ⟨rfl,rfl⟩

#print axioms fixed
#print axioms raw_corner
#print axioms corner_quasi
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K

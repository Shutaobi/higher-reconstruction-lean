import HigherReconstruction.HHBarCharHyperSpan
import HigherReconstruction.HHBarCharHyperConnect
import HigherReconstruction.HHBarCharDGCornerTransport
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

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] [CharZero k] (hb : Splits F b) (ad : Adapted T b)
    (M : Omission T b) (t : k)

/-- The concrete closed graded matrix units in the adapted algebra. -/
def link (s r : J → Bool) : Idem.Link (B.reduced ad s) (B.reduced ad r) := by
  let n := (B.connect s r).choose
  have hn := (B.connect s r).choose_spec
  let m := hn.choose
  have hm := hn.choose_spec
  let x := hm.choose
  have hx := hm.choose_spec
  let z := hx.choose
  obtain ⟨d,a,c,g,h,l,u,p,v,q,o⟩ := hx.choose_spec
  exact ⟨n,m,d,⟨x,a⟩,⟨z,c⟩,Subtype.ext g,Subtype.ext h,
    Subtype.ext l,Subtype.ext u,Subtype.ext p,Subtype.ext v,Subtype.ext q,Subtype.ext o⟩

def standardChoice (s r : J → Bool) :
    Iso (B.ordinaryP ad r).algebra (B.ordinaryP ad s).algebra :=
  ((B.link ad s r).image (MatrixBar.incl ad)).conjugation

def twistedChoice (s r : J → Bool) :
    Iso (B.twistedP M t r).algebra (B.twistedP M t s).algebra :=
  ((B.link M.ad s r).image (includeTwist M t)).conjugation

theorem standard_natural (s r : J → Bool) (x : (B.reduced ad r).c.X n) :
    (B.toOrdinary ad s).f.app n ((B.link ad s r).conjugation.eq n x) =
      (B.standardChoice ad s r).eq n ((B.toOrdinary ad r).f.app n x) :=
  (B.link ad s r).natural (MatrixBar.incl ad) x

theorem twisted_natural (s r : J → Bool) (x : (B.reduced M.ad r).c.X n) :
    (B.toTwist M t s).f.app n ((B.link M.ad s r).conjugation.eq n x) =
      (B.twistedChoice M t s r).eq n ((B.toTwist M t r).f.app n x) :=
  (B.link M.ad s r).natural (includeTwist M t) x

/-- The manuscript uses all E₁₁; our framed image uses all E₂₂.
These explicit signed isomorphisms compare the two conventions. -/
def paperIso : Iso
    (Upper.Endk (algebraMap k (R k I)) (B.primitive hb))
    (B.ordinaryP ad (fun _ => false)).algebra :=
  (B.primitiveIso hb ad).trans (B.standardChoice ad (fun _ => false) (fun _ => true))

def paperTwistIso : Iso
    (Upper.Endk (algebraMap k (R k I)) (B.primitiveTwist hb M t))
    (B.twistedP M t (fun _ => false)).algebra :=
  (B.primitiveTwistIso hb M t).trans (B.twistedChoice M t (fun _ => false) (fun _ => true))

#print axioms paperIso
#print axioms paperTwistIso
#print axioms standard_natural
#print axioms twisted_natural
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K

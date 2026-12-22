import HigherReconstruction.HHBarMonoOddMul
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
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! A comparison at *one* point. The input records concrete parity arrays in
the suspended convention: the minimal multiplications, a parity-graded
isomorphism with invertible unary term, and the bar identities. In applications
the isomorphism is supplied by the cited Smith theorem. The ring extension,
its signs, and the identification on actual frames are proved here. -/

structure Node (k : Type u) (I : Type v) [Field k] [Fintype I] [DecidableEq I] [CharZero k] where
  src : Palette k I
  tgt : Palette k I
  m : List src.S → Letters k src.S
  r : List tgt.S → Letters k tgt.S
  f : List src.S → Letters k tgt.S
  mmin : src.Minimal m
  rmin : tgt.Minimal r
  mg : Unfold.Parity src.g src.g 1 m
  rg : Unfold.Parity tgt.g tgt.g 1 r
  fg : Unfold.Parity src.g tgt.g 0 f
  iso : Function.Bijective (unary f)
  sq : (insertionBar src.g m).comp (insertionBar src.g m) = 0
  chain : (expand f).comp (insertionBar src.g m) = (insertionBar tgt.g r).comp (expand f)

namespace Node
variable (M : Node k I)

abbrev quant (d : Bool) := Unfold.lift d M.src.g M.src.g 1 M.m

abbrev model (d : Bool) := Unfold.lift d M.tgt.g M.tgt.g 1 M.r

abbrev arrow (d : Bool) := Unfold.lift d M.src.g M.tgt.g 0 M.f

theorem squares (d : Bool) :
    let b := insertionBar (Unfold.wt d M.src.g) (M.quant d)
    let c := insertionBar (Unfold.wt d M.tgt.g) (M.model d)
    b.comp b = 0 ∧ c.comp c = 0 := by
  have e := M.fg.isomorphism M.mg M.rg d M.iso M.sq M.chain
  exact ⟨e.1,e.2.1⟩

theorem even : Taylor.Input M.src.evenFrame M.tgt.evenFrame
    (M.arrow false) (M.quant false) (M.model false) :=
  ⟨M.src.to_even M.mmin, M.tgt.to_even M.rmin, M.fg.bij false M.iso,
    M.fg.grade false, M.fg.chain M.mg M.rg false M.chain⟩

theorem odd : Taylor.Input M.src.oddFrame M.tgt.oddFrame
    (M.arrow true) (M.quant true) (M.model true) :=
  ⟨M.src.to_odd M.mmin, M.tgt.to_odd M.rmin, M.fg.bij true M.iso,
    M.fg.grade true, M.fg.chain M.mg M.rg true M.chain⟩

theorem odd_extension (x : List (M.src.S × ℤ)) :
    M.quant true x = koszulSign k (Unfold.cross true M.src.g x) •
      Unfold.shift (x.map Prod.snd).sum
        (Unfold.double (M.quant false (Unfold.plain (x.map Prod.fst)))) ∧
    M.arrow true x = koszulSign k (Unfold.cross true M.src.g x) •
      Unfold.shift (x.map Prod.snd).sum
        (Unfold.double (M.arrow false (Unfold.plain (x.map Prod.fst)))) :=
  ⟨M.mg.clifford x,M.fg.clifford x⟩

end Node

#print axioms Node.squares
#print axioms Node.even
#print axioms Node.odd
#print axioms Node.odd_extension
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

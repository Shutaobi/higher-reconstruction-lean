import HigherReconstruction.HHBarUnmarkCOS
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

namespace Graph
/-! Application to the actual unfolded scalar deformation. The unit of
the middle arrow is deduced from its arity-two equation and invertibility,
not added as a condition on the countable descent data. -/
namespace Network
variable {T : Palette k I} (N : Network T)

theorem uncurved : N.m [] = 0 := vanish _ (w:=[]) (by simp)

theorem asUnit (d : Bool)
    (s : (insertionBar T.g N.m).comp (insertionBar T.g N.m) = 0) :
    UnitModel (Unfold.wt d T.g) (T.u,0) (lift d T.g T.g 1 N.m) where
  empty := by simp [Unfold.lift,N.uncurved]
  minimal a := by simp [Unfold.lift,N.minimal.zero]
  grade w a h := (N.grade.support d w a h).1
  square := N.grade.square d s
  unit := N.unital.extend d
end Network

section Units
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]
    {T : Frame D} {R : Frame E} {f : List T.B → Letters k R.B}
    {s : List T.B → Letters k T.B} {r : List R.B → Letters k R.B}

theorem array_one (a : Taylor.Input T R f s r) : f [T.u] = Finsupp.single R.u 1 := by
  have h := a.basis T.u
  rw [T.one,show a.f₁.e 1 = 1 from map_one a.f₁.ring] at h
  apply R.decode.injective
  rw [← h,R.decode_single,R.one]
end Units

namespace Angular.Family
universe z z'
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {K : Type z} [Field K] {K' : Type z'} [Field K']
    {T : Palette k I} {T' : Palette k I'}
    (D : Family K T) (D' : Family K' T')
    {h : MvPowerSeries I k} {h' : MvPowerSeries I' k}
    {d : Bool}

abbrev Cross (h : MvPowerSeries I k) (h' : MvPowerSeries I' k) (d : Bool) :=
  Route (Unfold.wt d T.g) (Unfold.wt d T'.g)
    (lift d T.g T.g 1 (D.actual h).m) (lift d T'.g T'.g 1 (D'.actual h').m)

theorem preserves_one (q : D.Cross D' h h' d) :
    q.terms [(T.u,0)] = Finsupp.single (T'.u,0) 1 := by
  cases d
  · have a : Taylor.Input T.evenFrame T'.evenFrame q.terms
        (lift false T.g T.g 1 (D.actual h).m) (lift false T'.g T'.g 1 (D'.actual h').m) :=
      ⟨T.to_even (D.actual h).minimal,T'.to_even (D'.actual h').minimal,
        q.bijective,q.graded,q.array_chain⟩
    exact array_one a
  · have a : Taylor.Input T.oddFrame T'.oddFrame q.terms
        (lift true T.g T.g 1 (D.actual h).m) (lift true T'.g T'.g 1 (D'.actual h').m) :=
      ⟨T.to_odd (D.actual h).minimal,T'.to_odd (D'.actual h').minimal,
        q.bijective,q.graded,q.array_chain⟩
    exact array_one a

theorem strict_middle (e : D.A4) (e' : D'.A4) (cos : COS41.{u,max u v} k)
    (q : D.Cross D' h h' d) :
    ∃ p : StrictRoute (T.u,0) (T'.u,0) (Unfold.wt d T.g) (Unfold.wt d T'.g)
        (lift d T.g T.g 1 (D.actual h).m) (lift d T'.g T'.g 1 (D'.actual h').m),
      ∀ a, p.arrow.terms [a] = q.terms [a] :=
  strictify cos ((D.actual h).asUnit d (D.square e h))
    ((D'.actual h').asUnit d (D'.square e' h')) q (D.preserves_one D' q)

end Angular.Family
end Graph
#print axioms Graph.Network.asUnit
#print axioms Graph.array_one
#print axioms Graph.Angular.Family.preserves_one
#print axioms Graph.Angular.Family.strict_middle
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

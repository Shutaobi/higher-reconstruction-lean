import HigherReconstruction.HHBarCharHExtBridge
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

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
universe w'
variable {I' : Type v} {J' : Type w'} [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] {b' : I' → P k I'} {F' : P k I'}
    {y w : J → I} {y' w' : J' → I'} {o : Option I} {o' : Option I'}
    {T : Finset I} {T' : Finset I'} {B : Blocks T b y w} {B' : Blocks T' b' y' w'}
    [CharZero k] (L : Layout B o) (L' : Layout B' o')
    (sq : o.isSome = true → ∃ a : k, a*a = -1)
    (sq' : o'.isSome = true → ∃ a : k, a*a = -1)
    (ad : Adapted T b) (ad' : Adapted T' b') (hb : Splits F b) (hb' : Splits F' b')
    (s : Shape o (Set.range w) b) (s' : Shape o' (Set.range w') b')

/-- The invariants plus the actual unmarked residual quasi-isomorphism,
preserved for the later formality argument. -/
def Match (b : I → P k I) (y w : J → I) (o : Option I)
    (b' : I' → P k I') (y' w' : J' → I') (o' : Option I') : Prop :=
  Fintype.card (Rest (axes y w o)) = Fintype.card (Rest (axes y' w' o')) ∧
  o.isSome = o'.isSome ∧
  Zigzag (model (Layout.simple b y w o) o.isSome) (model (Layout.simple b' y' w' o') o'.isSome)

include s s' in
theorem from_residual
    (z : Zigzag (model (Layout.simple b y w o) o.isSome)
      (model (Layout.simple b' y' w' o') o'.isSome)) :
    Match b y w o b' y' w' o' := by
  obtain ⟨eqN,eqB⟩ := (deep_simple y s).compare (deep_simple y' s') _ _ z
  exact ⟨eqN,eqB,z⟩

include L L' sq sq' s s' in
theorem from_corner
    (z : Zigzag (B.ordinaryP ad (fun _ => false)).algebra
      (B'.ordinaryP ad' (fun _ => false)).algebra) :
    Match b y w o b' y' w' o' :=
  from_residual s s' ((L.modelCorner sq ad).trans (z.trans (L'.modelCorner sq' ad').symm))

include L L' sq sq' s s' ad ad' in
theorem from_primitive
    (z : Zigzag (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I)) (B.primitive hb))
      (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I')) (B'.primitive hb'))) :
    Match b y w o b' y' w' o' :=
  from_residual s s'
    ((L.modelPrimitive sq ad hb).trans (z.trans (L'.modelPrimitive sq' ad' hb').symm))

#print axioms from_corner
#print axioms from_primitive
end HExt
end HigherReconstruction.Characteristic.K

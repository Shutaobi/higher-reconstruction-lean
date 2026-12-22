import HigherReconstruction.HHBarCharHExtConclude
import HigherReconstruction.DiagonalPointShape
import HigherReconstruction.DiagonalJetSample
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
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

/-- Disjoint labeled axes; there is no chosen Koszul column, projection,
dg model, derivative or cohomology presentation among the inputs. -/
structure Coordinates (y w : J → I) (o : Option I) : Prop where
  left : Function.Injective y
  right : Function.Injective w
  apart : ∀ j t, y j ≠ w t
  noLeft : ∀ j, some (y j) ≠ o
  noRight : ∀ j, some (w j) ≠ o

def quadratic (k : Type*) [Field k] (o : Option I) : P k I :=
  match o with
  | none => 0
  | some i => X i * X i

def splitF (y w : J → I) (o : Option I) (h : P k (Rest (axes y w o))) : P k I :=
  (∑ j, X (y j) * X (w j)) + quadratic k o + inlineP k (axes y w o) h

def columns (k : Type*) [Field k] (y w : J → I) (i : I) : P k I :=
  ∑ j, if i = y j then X (w j) else 0

def tab (k : Type*) [Field k] (o : Option I) (i : I) : P k I :=
  if some i = o then X i else 0

def tail (S : Finset I) (r : Rest S → P k (Rest S)) (i : I) : P k I :=
  if e : i ∉ S then inlineP k S (r ⟨i,e⟩) else 0

def raw (y w : J → I) (o : Option I) (r : Rest (axes y w o) → P k (Rest (axes y w o)))
    (i : I) : P k I :=
  columns k y w i + tab k o i + tail (axes y w o) r i

theorem column_sum (k : Type*) [Field k] (y w : J → I) :
    (∑ i, (X i : P k I) * columns k y w i) = ∑ j, X (y j) * X (w j) := by
  simp only [columns,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_eq_single (y j)]
  · rw [if_pos rfl]
  · intro i _ h;rw [if_neg h,mul_zero]
  · simp

theorem tab_sum (k : Type*) [Field k] (o : Option I) :
    (∑ i, (X i : P k I) * tab k o i) = quadratic k o := by
  cases o with
  | none => simp [tab,quadratic]
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp [tab,quadratic]
    · intro i _ h; simp [tab,h]
    · simp

theorem tail_sum (S : Finset I) {r : Rest S → P k (Rest S)}
    {h : P k (Rest S)} (hr : Splits h r) :
    (∑ i, (X i : P k I) * tail S r i) = inlineP k S h := by
  rw [sum_rest S _ (fun j hj => by rw [tail,dif_neg (not_not.mpr hj),mul_zero]),← hr,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [tail,dif_pos i.property,map_mul,inlineP,substAlgHom_X]
  rfl

variable {r : Rest (axes y w o) → P k (Rest (axes y w o))}
    {h : P k (Rest (axes y w o))}

theorem raw_split (hr : Splits h r) :
    Splits (splitF y w o h) (raw y w o r) := by
  simp only [Splits,raw,mul_add,Finset.sum_add_distrib,column_sum,tab_sum,tail_sum _ hr,splitF]

#print axioms raw_split
#print axioms tail_sum
end Polar
end HExt
end HigherReconstruction.Characteristic.K

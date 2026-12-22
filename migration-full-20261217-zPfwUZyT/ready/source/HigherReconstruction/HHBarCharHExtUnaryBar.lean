import HigherReconstruction.HHBarCharHExtUnaryResult
import HigherReconstruction.HHBarCharHExtUnaryQuot
import HigherReconstruction.HHBarCharHExtUnaryBilinear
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
variable [Fintype J] [DecidableEq J] [CharZero k]

namespace Input
section Even
variable {T : Frame (evenWeights k I)} {S : Frame (evenWeights k J)}
  {c : List T.B → Letters k S.B} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
  (a : Input T S c s t)

/-- The canonical normalization is constructed entirely from c. -/
def even : Normal (evenWeights k I) (evenWeights k J) a.f₁ :=
  evenNormal a.f₁ a.respects

theorem even_bar :
    let L := a.even.toStrict
    let f := adjusted T S c L
    let t' := transfer (linear T S L) t
    let A := evenGL L
    let d := evenScalar L
    (∀ v, a.f₁.e (sectionOne v) - sectionOne (A v) ∈ Intrinsic.square k (Exterior k J)) ∧
    IsNilpotent (a.f₁.e (U k I) - d.val • U k J) ∧
    (∀ v, L.e.symm (sectionOne v) = sectionOne (A.symm v)) ∧
    L.e.symm (U k J) = (d⁻¹).val • U k I ∧
    Input T T f s t' ∧ Function.Bijective (expand f) ∧
    (∀ i, T.e i ≤ Fintype.card I) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) ∧
    (∀ n x, x ∈ powers k (Exterior k I) n →
      a.even.unary x - x ∈ powers k (Exterior k I) (n+1)) := by
  obtain ⟨h,p,w⟩ := even_congruences a.even
  obtain ⟨_,g,_,d⟩ := even_formula a.even.toStrict
  refine ⟨h,p,g,d,a.normalized a.even,a.bijective a.even,even_bound T,?_,w⟩
  intro i j
  rw [a.singleton a.even i]
  exact a.even.positive T i j

end Even

section Odd
open Clifford
variable {T : Frame (oddWeights k I)} {S : Frame (oddWeights k J)}
  {c : List T.B → Letters k S.B} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
  (a : Input T S c s t)

/-- No choice of a square root of the period scaling: its signed root
is determined by the unmarked image of q itself. -/
def odd : Normal (oddWeights k I) (oddWeights k J) a.f₁ :=
  oddNormal a.f₁ a.respects

theorem odd_bar :
    let L := a.odd.toStrict
    let f := adjusted T S c L
    let t' := transfer (linear T S L) t
    let A := oddGL L
    let d := lambda L
    (∀ v, a.f₁.e (base (sectionOne v)) - base (sectionOne (A v)) ∈
      Intrinsic.square k (Clifford k J)) ∧
    IsNilpotent (a.f₁.e (Q k I) - d.val • Q k J) ∧
    IsNilpotent (a.f₁.e (base (U k I)) - d.val^2 • base (U k J)) ∧
    (∀ v, L.e.symm (base (sectionOne v)) = base (sectionOne (A.symm v))) ∧
    L.e.symm (Q k J) = (d⁻¹).val • Q k I ∧
    L.e.symm (base (U k J)) = (d⁻¹).val^2 • base (U k I) ∧
    Input T T f s t' ∧ Function.Bijective (expand f) ∧
    (∀ i, T.e i ≤ Fintype.card I) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) ∧
    (∀ n x, x ∈ powers k (Clifford k I) n →
      a.odd.unary x - x ∈ powers k (Clifford k I) (n+1)) := by
  obtain ⟨h,p,r,w⟩ := odd_congruences a.odd
  obtain ⟨_,g,_,d,_,e⟩ := odd_formula a.odd.toStrict
  refine ⟨h,p,r,g,d,e,a.normalized a.odd,a.bijective a.odd,odd_bound T,?_,w⟩
  intro i j
  rw [a.singleton a.odd i]
  exact a.odd.positive T i j

end Odd

#print axioms even_bar
#print axioms odd_bar
#print axioms normalized_chain
#print axioms transfer_sq
end Input
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K

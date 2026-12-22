import HigherReconstruction.HHBarCharHExtPolarRaise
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

/-- Only the split equation and separation of its coordinates, with no
assumption that any given axes are already maximally omitted. -/
structure Split (k : Type u) [Field k] (I : Type v) [Fintype I] [DecidableEq I]
    (J : Type w) [Fintype J] where
  y : J → I
  w : J → I
  o : Option I
  coord : Coordinates y w o
  h : P k (Rest (axes y w o))
  order : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o))) ^ 3

namespace Split
variable (A : Split k I J) [CharZero k]

abbrev residual := Rest (axes A.y A.w A.o)

abbrev potential : P k I := splitF A.y A.w A.o A.h

theorem exists_normal : ∃ (g : P k A.residual) (U : Finset I),
      g ∈ IsLocalRing.maximalIdeal (P k A.residual)^3 ∧
      Contact A.h g ∧ Contact A.potential (splitF A.y A.w A.o g) ∧
      Flow.Maximal U (splitF A.y A.w A.o g) := by
  have e : FormalCoordinateErasure.erase ∅ A.potential = A.potential :=
    erase_whole _ (by simp)
  obtain ⟨g,U,_,hg,c,d,m⟩ := A.coord.maximize A.order e
  exact ⟨g,U,hg,c,d,m⟩

def normalized : Data k I J where
  y := A.y
  w := A.w
  o := A.o
  coord := A.coord
  h := A.exists_normal.choose
  order := A.exists_normal.choose_spec.choose_spec.1
  T := A.exists_normal.choose_spec.choose
  omitted := A.exists_normal.choose_spec.choose_spec.2.2.2

theorem residual_contact : Contact A.h A.normalized.h :=
  A.exists_normal.choose_spec.choose_spec.2.1

theorem contact : Contact A.potential A.normalized.potential :=
  A.exists_normal.choose_spec.choose_spec.2.2.1

theorem hyp : Nonempty (Hyp A.potential ≃ₐ[k] Hyp A.normalized.potential) :=
  A.contact.quotient

theorem zero_iff : A.h = 0 ↔ A.normalized.h = 0 := A.residual_contact.zero_iff

theorem preserves_nonzero (nz : A.potential ≠ 0) : A.normalized.potential ≠ 0 :=
  mt A.contact.zero_iff.mpr nz

theorem maximal : Flow.Maximal A.normalized.T A.normalized.potential :=
  A.normalized.omitted

#print axioms residual_contact
#print axioms contact
#print axioms hyp
#print axioms zero_iff
#print axioms maximal
end Split
end Polar
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.DiagonalGraphMatrix
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
variable {b' : J₀ → P k J₀} (C' : Chart U b')
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
open PointRecovery.Morita.Hoch
universe ρ
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




abbrev Atlas := Reading.{u,max u v,(max u v)+1,ρ} C.geometry.dg

/-- Literal restriction along B=End(K) ↪ C (Keller §4.6 b,c).
The only representative data are restriction of empty words and
preservation of support in arity zero on strictly central families.
The full comparison is localized ONLY when the concrete inclusion
is full and the framed category is built from its image. -/
structure FullRestriction (C : Chart T b) (A : Atlas.{u,v,ρ} C) where
  run : Transfer A.groups (fullValues b)
  rep : A.Rep → (fullSource b).bar.cycles (-1)
  induces : ∀ x, run.run (-1) (A.classOf x) = (fullSource b).bar.cls (-1) (rep x)
  empty : ∀ x, C.fullHead (rep x) = (A.jet x).z C.Kpoint
  strict : ∀ z : C.geometry.dg.Strict, ∃ x : A.Rep, (A.jet x).z = z.z ∧
    (fullSource b).bar.Strict (rep x)
  bij : (∀ n, Function.Bijective (C.wholeIn.push () () n)) →
    (∀ x : Subtype C.thick, Cones.Thick (algebraMap k (R k I))
      (C.wholeIn.obj ()).val x.val) → run.Bij

namespace FullRestriction
variable {C} {𝒜 : Atlas.{u,v,ρ} C} (R : FullRestriction C 𝒜)

theorem bijective : R.run.Bij := R.bij C.whole_full fun x => x.property

def lift : Transfer (fullValues b) 𝒜.groups := R.run.inv R.bijective

theorem lift_bij : R.lift.Bij := R.run.inv_bij _

theorem scalar (i : I) :
    𝒜.act (R.lift.run (-1) (Vector.z b i)) = C.acting i := by
  obtain ⟨x,hx,hq⟩ := R.strict (C.axis i)
  have h : R.rep x = Vector.axisCycle b i := by
    apply C.fullHead_injective _ _ hq ⟨_,rfl⟩
    rw [R.empty,hx,C.fullHead_axis]
  have e : R.lift.run (-1) (Vector.z b i) = 𝒜.classOf x := by
    apply (R.bijective (-1)).injective
    rw [lift,R.run.after_inv,R.induces,h]
    rfl
  rw [e,𝒜.on_rep,← C.axis_class]
  apply Table.Center.ext
  intro j
  change Table.degreeZero ((𝒜.jet x).z j) = Table.degreeZero ((C.axis i).z j)
  rw [hx]

def character : Character C where
  act x := 𝒜.act (R.lift.run (-1) x)
  scalar := R.scalar

#print axioms bijective
#print axioms scalar
#print axioms character
#check Atlas
end FullRestriction
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end

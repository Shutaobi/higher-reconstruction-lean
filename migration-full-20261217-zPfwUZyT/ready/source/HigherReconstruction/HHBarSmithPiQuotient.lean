import HigherReconstruction.HHBarSmithPiBase
import HigherReconstruction.HHBarDescent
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! The cohomology quotient of a total differential δ.
We restrict Π to cycles, then descend without assuming quasi-isomorphism. -/
namespace SmithPi
open HigherReconstruction.HHBarMap.Unary (H boundaries)
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]
  (δ : U →ₗ[k] U) (testMap : U →ₗ[k] V) (φ : W →ₗ[k] U)

def projection (hp : ∀ x, testMap (δ x) = 0) : H δ →ₗ[k] V :=
  (boundaries δ).liftQ (testMap.comp (LinearMap.ker δ).subtype) (by
    intro x hx
    obtain ⟨y,hy⟩ : ∃ y, δ y = x.val := hx
    change testMap x.val = 0
    rw [← hy,hp])

def onClasses (z : ∀ x, δ (φ x) = 0) : W →ₗ[k] H δ :=
  (boundaries δ).mkQ.comp (φ.codRestrict (LinearMap.ker δ) z)

theorem projection_first (hp : ∀ x, testMap (δ x) = 0) (z : ∀ x, δ (φ x) = 0) :
    (projection δ testMap hp).comp (onClasses δ φ z) = testMap.comp φ := rfl

theorem quotient_eq (x y : LinearMap.ker δ) :
    (boundaries δ).mkQ x = (boundaries δ).mkQ y ↔ ∃ z, δ z = x.val-y.val :=
  Submodule.Quotient.eq _

theorem projection_injective (hp : ∀ x, testMap (δ x) = 0)
    (test : ∀ x, δ x = 0 → testMap x = 0 → ∃ y, δ y = x) :
    Function.Injective (projection δ testMap hp) := by
  intro x y eq
  obtain ⟨x,rfl⟩ := (boundaries δ).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (boundaries δ).mkQ_surjective y
  change testMap x.val = testMap y.val at eq
  apply (quotient_eq δ x y).mpr
  apply test _ (x-y).property
  change testMap (x.val-y.val) = 0
  rw [map_sub,eq,sub_self]

theorem comparison (hp : ∀ x, testMap (δ x) = 0)
    (test : ∀ x, δ x = 0 → testMap x = 0 → ∃ y, δ y = x)
    (z : ∀ x, δ (φ x) = 0)
    (triangle : Function.Bijective (testMap.comp φ)) :
    Function.Bijective (onClasses δ φ z) ∧ Function.Bijective (projection δ testMap hp) := by
  rw [← projection_first δ testMap φ hp z] at triangle
  have i := projection_injective δ testMap hp test
  refine ⟨⟨?_,?_⟩, i, ?_⟩
  · exact fun _ _ eq => triangle.1 (congrArg (projection δ testMap hp) eq)
  · intro y
    obtain ⟨x,hx⟩ := triangle.2 (projection δ testMap hp y)
    exact ⟨x,i hx⟩
  · intro y
    obtain ⟨x,hx⟩ := triangle.2 y
    exact ⟨onClasses δ φ z x,hx⟩

theorem quasi (z : ∀ x, δ (φ x) = 0) (bij : Function.Bijective (onClasses δ φ z)) :
    (∀ x y, φ x = δ y → x = 0) ∧ (∀ y, δ y = 0 → ∃ x v, φ x = y + δ v) := by
  constructor
  · intro x y hy
    apply bij.1
    rw [map_zero]
    change (boundaries δ).mkQ ⟨φ x,z x⟩ = 0
    rw [← map_zero (boundaries δ).mkQ]
    apply (quotient_eq δ _ _).mpr
    refine ⟨y,?_⟩
    change δ y = φ x - 0
    rw [hy,sub_zero]
  · intro y hy
    obtain ⟨x,hx⟩ := bij.2 ((boundaries δ).mkQ ⟨y,hy⟩)
    obtain ⟨v,hv⟩ := (quotient_eq δ ⟨φ x,z x⟩ ⟨y,hy⟩).mp hx
    change δ v = φ x - y at hv
    refine ⟨x,v,?_⟩
    rw [hv]
    abel

#print axioms projection_first
#print axioms quotient_eq
#print axioms projection_injective
#print axioms comparison
#print axioms quasi
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.DiagonalBRTVReversible
import HigherReconstruction.DiagonalBRTVFreeHull
import HigherReconstruction.DiagonalBRTVAdmitHull
import HigherReconstruction.DiagonalGraphGenerator
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} {φ : k →+* A}
    {K U : Probe A p}


theorem framed_hull {P : Probe A p → Prop} (h : P = Cones.Thick φ K)
    (e : P K) (x : Subtype P) :
    (framed φ P).dg.Hull ⟨K,e⟩ x := by
  have z : P = (factors p φ).dg.Hull K := by
    rw [h]
    funext U
    exact propext ⟨to_hull,from_hull⟩
  clear h
  subst P
  exact Table.Hull.generator (L:=(factors p φ).dg) K x

#print axioms framed_hull
end Slice
end HigherReconstruction.PointRecovery.Morita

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

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500




variable (ad : Adapted T b)
    (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u)
local notation "N" => (deform ad hu gu)
local notation "P₀" => (PointRecovery.point hb)
local notation "Kₜ" => (Differential.object (Differential.changed hb N t))
local notation "φ" => (algebraMap k (R k I))
local notation "𝒞" => (framed φ (Cones.Thick φ P₀))

/-- The actual dg embedding B₀ → End(Kₜ) → thick(K). -/
def rightIn : (Table.single (algebra ad)).Embedding (𝒞).dg :=
  (Table.Embedding.singleAt (L:=Table.single (twisted N t)) () (algebra ad)
    (includeTwist N t) (twist_quasi N t)).combine
    (Table.Embedding.singleAt (L:=(𝒞).dg) ⟨Kₜ,(at_deform hb t ad hu gu).thick φ⟩
      (twisted N t) (Differential.twistIso hb N t).arrow (Differential.twistIso hb N t).quasi)

/-- The ordinary comparison B₀ → End(K) → thick(K). -/
def leftIn : (Table.single (algebra ad)).Embedding (𝒞).dg :=
  (Table.Embedding.singleAt (L:=Table.single (ordinaryAlgebra b)) ()
    (algebra ad) (incl ad) (incl_quasi ad)).combine
    (Table.Embedding.singleAt (L:=(𝒞).dg) ⟨P₀,.start⟩ (ordinaryAlgebra b)
      (Differential.ordinaryIso hb).arrow (Differential.ordinaryIso hb).quasi)

/-- A dg Morita roof in the literal generator criterion: the same
dg algebra B₀ maps quasi-fully faithfully into the same framed support,
at the two stipulated objects, both generating by actual dg cones. -/
theorem roof :
    ((leftIn hb ad).obj ()).val = P₀ ∧
    ((rightIn hb t ad hu gu).obj ()).val = Kₜ ∧
    (∀ x, (𝒞).dg.Hull ((leftIn hb ad).obj ()) x) ∧
    (∀ x, (𝒞).dg.Hull ((rightIn hb t ad hu gu).obj ()) x) :=
  ⟨rfl,rfl,Slice.framed_hull rfl .start,
    Slice.framed_hull (twist_thick hb t ad hu gu) ((at_deform hb t ad hu gu).thick φ)⟩

#print axioms leftIn
#print axioms rightIn
#print axioms roof
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end

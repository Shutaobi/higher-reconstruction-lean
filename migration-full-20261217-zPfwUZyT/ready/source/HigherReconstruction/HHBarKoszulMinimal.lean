import HigherReconstruction.HHBarKoszulSmith
import HigherReconstruction.HHBarKoszulSquare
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
/-! A fully typed integer minimal model for the actual dg target.
Its map need not be strictly unital; there is no marking data. -/
open BarVariation (insertionBar)
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A}

structure Minimal (b : I → P k I) (d : Bool) (h : A → ℤ) (m : List A → Letters k A) where
  vanishes : ∀ a, m [a] = 0
  form : HigherReconstruction.Characteristic.Form h 1 (insertionBar h m)
  squares : (insertionBar h m).comp (insertionBar h m) = 0
  arrow : Arrow b d h m

def Minimal.cohomology (V : Minimal b d h m) (n : ℤ) :
    Fiber k h (n-1) ≃ₗ[k] H (model b d).c n := V.arrow.onH n

theorem Minimal.representation (V : Minimal b d h m) :
    let D := insertionBar (graded k I d) (operations b d)
    let E := insertionBar h m
    D.comp D = 0 ∧ E.comp E = 0 ∧
    (expand V.arrow.f).comp E = D.comp (expand V.arrow.f) ∧
    ∀ (n : ℤ) (x : Fiber k h (n-1)),
      V.cohomology n x = cls (model b d).c n (V.arrow.cycle n x) ∧
      (V.arrow.cycle n x).val = dg b d n (V.arrow.first n x) ∧
      (V.arrow.first n x).val = unary V.arrow.f x.val :=
  ⟨target_square b d,V.squares,V.arrow.chain,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

/-- Phase-one external input for Keller §3.3. The two minimal models
have maps to the *actual* two dg algebras, and the path between those
dg algebras consists of k-linear quasi-isomorphisms in either direction.
There is no map prescribed on their periods or on cohomology. -/
def Uniqueness (k : Type u) [Field k] (I J : Type v) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (d : Bool) : Prop :=
  ∀ {A B : Type (max u v)} {h : A → ℤ} {t : B → ℤ}
    {m : List A → Letters k A} {r : List B → Letters k B}
    {a : I → P k I} {b : J → P k J},
    Minimal a d h m → Minimal b d t r →
    PointRecovery.Morita.Zigzag (model a d) (model b d) →
    Nonempty (Unfold.Route h t m r)

#print axioms Minimal.cohomology
#print axioms Minimal.representation
#print axioms Uniqueness
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K

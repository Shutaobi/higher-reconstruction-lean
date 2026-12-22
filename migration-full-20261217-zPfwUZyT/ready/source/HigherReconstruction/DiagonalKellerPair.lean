import HigherReconstruction.DiagonalCentralCone
import HigherReconstruction.DiagonalCentralAxis
import HigherReconstruction.DiagonalActionOperator

/-!
# Common perfect category, its restrictions, and the precise Keller input

X = F(K), Y = K' in perf(B'). The absolute Hochschild classes of the
common enhancement are supplied together with their degree-zero action as
graded-central natural transformations. Restriction is evaluation on the
full dg subcategory on a generator, using the given identification of its
graded endomorphisms with H(End(K)) or H(End(K')). We only use the ordinary
composition formula in degree zero. No equality between evaluations at
different generators, and no coordinate-specific condition, is imposed.
-/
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
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open GeneratorAction
universe c d a
namespace Keller
variable {C : Type c} [CategoryTheory.Category.{d} C] [CategoryTheory.Preadditive C]
    {D : Triangles C} {X Y : C}

structure Ambient (k : Type u) [Field k] (D : Triangles C) where
  HH : ℤ → Type a
  [group : ∀ p, AddCommGroup (HH p)]
  [module : ∀ p, Module k (HH p)]
  bracket : ∀ p q : ℤ, HH p → HH q → HH (p+q)
  unit : HH (-1)
  action : HH (-1) → D.Central

attribute [instance] Ambient.group Ambient.module

structure Restriction (A : Ambient k D) (b : I → P k I) (X : C) where
  generates : ∀ Z, D.Thick X Z
  identify : DiagonalClasses.H (ordinaryK b) 0 ≃+ CategoryTheory.End X
  product : ∀ x y : cycles (ordinaryK b) 0,
    identify (cls (ordinaryK b) 0 (cmul b (n:=0) (m:=0) x y)) =
      identify (cls (ordinaryK b) 0 x) * identify (cls (ordinaryK b) 0 y)
  restrict : ∀ p, A.HH p →ₗ[k] (fullSource b).bar.HH p
  eval : ∀ x : A.HH (-1), (A.action x).value X =
    identify (pointIso (noOmission b) (-1) ((fullSource b).bar.chi (-1) (restrict (-1) x)))

variable {A : Ambient k D} (M : Restriction A b X)

/-- Phase-one external input on the named restriction at a perfect generator:
Keller, Derived invariance of higher structures, §4.6(b),(c).
This is not asserted for a freely chosen map of graded vector spaces. -/
structure Keller46 : Prop where
  iso : (∀ Z, D.Thick X Z) → ∀ p, Function.Bijective (M.restrict p)
  bracket : ∀ p q x y, M.restrict (p+q) (A.bracket p q x y) =
    (fullSource b).bar.bracket p q (M.restrict p x) (M.restrict q y)
  unit : M.restrict (-1) A.unit = Vector.one b

namespace Restriction
variable (hM : Keller46 M)

def equ (hM : Keller46 M) (p : ℤ) : A.HH p ≃ₗ[k] (fullSource b).bar.HH p :=
  LinearEquiv.ofBijective (M.restrict p) (hM.iso M.generates p)

theorem action_of_lift (i : I) :
    (A.action ((M.equ hM (-1)).symm (Vector.z b i))).value X = 0 := by
  rw [M.eval]
  change M.identify (pointIso (noOmission b) (-1) ((fullSource b).bar.chi (-1)
    ((M.equ hM (-1)) ((M.equ hM (-1)).symm (Vector.z b i))))) = _
  rw [LinearEquiv.apply_symm_apply,Vector.coordinate_action,map_zero]

theorem nil_at (i : I) (Y : C) :
    IsNilpotent ((A.action ((M.equ hM (-1)).symm (Vector.z b i))).value Y) :=
  (A.action _).supported (M.action_of_lift hM i) (M.generates Y)

#print axioms action_of_lift
#print axioms nil_at
end Restriction
end Keller
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end

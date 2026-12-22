import HigherReconstruction.HHBarSmithStrictCompare
import HigherReconstruction.HHBarCFSquare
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

namespace Graph.Angular
universe z δ
variable {K : Type z} [Field K] {T : Palette k I} {j : ℕ}
open scoped Classical
/-! The universal variables are exactly the available scalar cubic
and higher monomials. The actual angular family is fixed independently
of h. Its integrated factor, admissibility and Koszul signs do not
depend on the coefficients which will be substituted. -/
abbrev Mon (I : Type*) := {α : I →₀ ℕ // 3 ≤ α.degree}
abbrev Poly (k I : Type*) [Field k] := MvPolynomial (Mon I) k
def specialize (h : P k I) (α : Mon I) := -MvPowerSeries.coeff α.val h

def alphabet (T : Palette k I) : Fintype T.S :=
  letI : Module.Finite k (KoszulModel.SmithPi.E₀ k I) :=
    Module.Finite.of_basis (exteriorPiBasis k I)
  FiniteDimensional.fintypeBasisIndex (Module.Basis.ofRepr T.evaluation.symm)

structure Term (K : Type z) [Field K] (T : Palette k I) where
  graph : Data K T
  labels : List (Mon I)
  valence : labels.map (fun a => a.val.degree) = graph.shape.valence
  nonlinear : 2 ≤ labels.length

namespace Term
variable (D : Term K T)

theorem multiple : D.graph.shape.valence.length ≠ 1 := by
  rw [← D.valence,List.length_map]
  have := D.nonlinear
  omega

def poly (w : List T.S) (a : T.S) : Poly k I :=
  (D.labels.map (fun α => (MvPolynomial.X α : Poly k I))).prod *
    MvPolynomial.C (D.graph.asTerm.eval w a)

def atSeries (h : P k I) : Data K T :=
  { D.graph with coefficient := fun w => (D.labels.map (specialize h)).prod *
      D.graph.coefficient w }

theorem evaluate (h : P k I) (w : List T.S) (a : T.S) :
    MvPolynomial.aeval (specialize h) (D.poly w a) =
      (D.atSeries h).asTerm.eval w a := by
  have z : (D.atSeries h).value w =
      (D.labels.map (specialize h)).prod * D.graph.value w := by
    change D.graph.scalar (D.graph.integrate D.graph.top) *
      ((D.labels.map (specialize h)).prod * D.graph.coefficient w) = _
    exact mul_left_comm _ _ _
  simp only [poly,map_mul,map_list_prod,List.map_map,Function.comp_def,
    MvPolynomial.aeval_X,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply,
    Summand.eval,Data.asTerm,z,Finsupp.smul_apply,smul_eq_mul]
  rw [mul_assoc]
  rfl

end Term
end Graph.Angular
#print axioms Graph.Angular.alphabet
#print axioms Graph.Angular.Term.evaluate
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

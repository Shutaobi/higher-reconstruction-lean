import HigherReconstruction.HHBarCFFields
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
/-! HKR star normalization: every labelled permutation and the
factor 1/j! are included before taking coefficients. -/
def mono (hj : 3 ≤ j) (a : Star.Label I j) : Mon I :=
  ⟨a.1.val,by rw [Smith.in_layer.mp a.1.property];exact hj⟩

def starPoly (C : Star.Twists T) (hj : 3 ≤ j) (a : Star.Label I j)
    (w : List T.S) (b : T.S) : Poly k I :=
  MvPolynomial.X (mono hj a) * MvPolynomial.C
    ((Star.node T C (Smith.representative a.1 ∘ a.2) hj 1).eval w b)

theorem star_eval (C : Star.Twists T) (hj : 3 ≤ j) (a : Star.Label I j)
    (w : List T.S) (b : T.S) (h : P k I) :
    MvPolynomial.aeval (specialize h) (starPoly C hj a w b) = (Star.entry T C h hj a).eval w b := by
  simp only [starPoly,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply,specialize,mono,Star.entry,
    Summand.eval,Star.node,Finsupp.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem sum_at (xs : List (Letters k T.S)) (b : T.S) :
    xs.sum b = (xs.map (fun z => z b)).sum := by
  induction xs with
  | nil => rfl
  | cons z t ih => rw [List.map_cons,List.sum_cons,List.sum_cons,Finsupp.add_apply,ih]

def starSum (C : Star.Twists T) (hj : 3 ≤ j) (w : List T.S) (b : T.S) : Poly k I :=
  ((Finset.univ : Finset (Star.Label I j)).toList.map fun a => starPoly C hj a w b).sum

theorem star_sum (C : Star.Twists T) (hj : 3 ≤ j) (w : List T.S) (b : T.S) (h : P k I) :
    MvPolynomial.aeval (specialize h) (starSum C hj w b) =
      correction (Star.nodes T C h hj) w b := by
  rw [starSum,map_list_sum,correction,sum_at]
  simp only [Star.nodes,List.map_map,Function.comp_def,star_eval]

end Graph.Angular
#print axioms Graph.Angular.star_sum
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.HHBarSmithSourceGraph
import HigherReconstruction.HHBarSmithPackExchange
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

namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open Smith.Pack
open scoped Classical
variable {α β : I →₀ ℕ}
/-! Read an actual formal matrix at any commutative multidegree,
and express composition by the full Cauchy product. -/
def extractAt (α : I →₀ ℕ) (x : Plain k I) : End₀ k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis k I)).symm
    (fun i j => coeff α (coeffs x i j))

theorem extractAt_entry (α : I →₀ ℕ) (x : Plain k I) (i j : Leg I) :
    coeffs (extractAt α x) i j = coeff α (coeffs x i j) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,extractAt,AlgEquiv.apply_symm_apply]

def lineEntry (i j : Leg I) : End₀ k I →ₗ[k] k where
  toFun t := coeffs t i j
  map_add' _ _ := by simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]
  map_smul' c x := coeffs_smul c x i j

def extract (α : I →₀ ℕ) : Plain k I →ₗ[k] End₀ k I where
  toFun t := extractAt α t
  map_add' x y := by
    apply coeffs_ext
    intro i j
    rw [extractAt_entry,KoszulModel.SmithAdic.add_entry,map_add]
    exact ((map_add (lineEntry i j) _ _).trans
      (congrArg₂ (· + ·) (extractAt_entry α x i j) (extractAt_entry α y i j))).symm
  map_smul' c x := by
    apply coeffs_ext
    intro i j
    change coeffs (extractAt α (c • x)) i j = coeffs (c • extractAt α x) i j
    rw [extractAt_entry,KoszulModel.plain_smul,coeffs_smul,coeff_C_mul,
      coeffs_smul,extractAt_entry]

theorem extract_entry (α : I →₀ ℕ) (x : Plain k I) (i j : Leg I) :
    coeffs (extract α x) i j = coeff α (coeffs x i j) := extractAt_entry _ _ _ _

theorem extracts {x y : Plain k I} (h : ∀ α, extract α x = extract α y) : x = y := by
  apply coeffs_ext
  intro i j
  apply MvPowerSeries.ext
  intro α
  rw [← extract_entry,← extract_entry,h]

theorem sum_entry {A : Type*} (s : Finset A) (f : A → End₀ k I) (i j : Leg I) :
    coeffs (∑ a ∈ s, f a) i j = ∑ a ∈ s, coeffs (f a) i j := map_sum (lineEntry i j) f s

theorem extract_parity (α : I →₀ ℕ) (x : Plain k I) :
    extract α (parity x) = parity (extract α x) := by
  apply coeffs_ext
  intro i j
  rw [extract_entry,coeffs_parity,twist_map,twist_map,coeffs_parity,extract_entry]

theorem extract_mul (α : I →₀ ℕ) (x y : Plain k I) :
    extract α (x*y) = ∑ d ∈ Finset.antidiagonal α, extract d.1 x * extract d.2 y := by
  apply coeffs_ext
  intro i j
  rw [extract_entry,coeffs_mul,map_sum,sum_entry]
  simp only [coeffs_mul,extract_entry,coeff_mul]
  exact Finset.sum_comm

theorem extract_scalar (α : I →₀ ℕ) (h : P k I) :
    extract α (CompletedDiagonalOperators.scalar h) = (coeff α h) • (1:End₀ k I) := by
  apply coeffs_ext
  intro i j
  rw [extract_entry,coeffs_smul]
  simp only [coeffs,CompletedDiagonalOperators.scalar_apply,map_smul,
   Module.Basis.repr_self,Finsupp.smul_apply,smul_eq_mul,Module.End.one_apply]
  by_cases e : i = j <;> simp [e]

end Tail
#print axioms Tail.extract_mul
#print axioms Tail.extract_scalar
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

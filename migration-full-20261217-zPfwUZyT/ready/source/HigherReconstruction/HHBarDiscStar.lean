import HigherReconstruction.HHBarDiscGenerator
import HigherReconstruction.HHBarDiscSupport
import HigherReconstruction.HHBarDiscPresent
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

/-! Evaluation of the actual first graph on ordered generators. All
derivatives here are the exterior contractions. Projecting the
result, not an assumed scalar answer, gives the Kronecker contractions. -/

namespace Graph
variable (T : Palette k I) {j : ℕ}

def singletons (v : List I) := v.map fun i => [i]

theorem run_gens (d a : List I) :
    run T (singletons d) (a.map T.gen) =
      if a=d then 1 else 0 := by
  induction d generalizing a with
  | nil => cases a <;> simp [run,singletons]
  | cons i d ih =>
    cases a with
    | nil => simp [run,singletons]
    | cons j a =>
      change hit [i] (theta k j) * run T (singletons d) (a.map T.gen) = _
      rw [hit,hit,diff_theta,ih]
      by_cases f : j=i
      · subst j;simp
      · simp [f]

def ordered (d : Fin j → I) (w : List T.S) :=
  encode T (run T (singletons (List.ofFn d)) w)

theorem ordered_gens (d a : Fin j → I) :
    ordered T d ((List.ofFn a).map T.gen) =
      Smith.partials k d a • Finsupp.single T.u 1 := by
  rw [ordered,run_gens,Smith.kronecker]
  by_cases e : a=d
  · subst a;rw [if_pos rfl,if_pos rfl,one_smul,encode_one]
  · rw [if_neg (mt List.ofFn_inj.mp e),if_neg e,zero_smul,map_zero]

def symmetrized (d : Fin j → I) (c : k) (w : List T.S) : Letters k T.S :=
  (c / (Nat.factorial j:k)) •
    ∑ σ : Equiv.Perm (Fin j), ordered T (d ∘ σ) w

theorem symmetrized_gens (d a : Fin j → I) (c : k) :
    symmetrized T d c ((List.ofFn a).map T.gen) =
      Finsupp.single T.u (c * Smith.symmetric k d a) := by
  simp only [symmetrized,ordered_gens]
  rw [← Finset.sum_smul,smul_smul,Smith.symmetric,
    Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [div_mul_eq_mul_div, mul_div_assoc]

/-- All monomials of the given total degree, unmarked. -/
def first (h : MvPowerSeries I k) (j : ℕ) (w : List T.S) : Letters k T.S :=
  ∑ d : ↥(Smith.layer I j), symmetrized T (Smith.representative d)
    (-(MvPowerSeries.coeff d.val h)) w

theorem first_gens (h : MvPowerSeries I k) (d : ↥(Smith.layer I j))
    (a : Fin j → I) (ha : Smith.ind a = d.val) :
    first T h j ((List.ofFn a).map T.gen) =
      Finsupp.single T.u (-(MvPowerSeries.coeff d.val h) *
        Smith.symmetric k (Smith.representative d) a) := by
  rw [first,Finset.sum_eq_single d]
  · exact symmetrized_gens _ _ _ _
  · intro e _ ne
    have r : Smith.ind (Smith.representative e) ≠ Smith.ind a := by
      rw [Smith.represents,ha]
      exact fun he => ne (Subtype.ext he)
    rw [symmetrized_gens, Smith.sym_zero r,mul_zero,Finsupp.single_zero]
  · intro z
    exact False.elim (z (Finset.mem_univ _))

end Graph

#print axioms Graph.ordered_gens
#print axioms Graph.first_gens
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.HHBarMonoPalette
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

/-! A locally finite unipotent triangular map is bijective without a
uniform bound on weights or an ambient finite-dimensionality hypothesis.
Every step stays in the algebraic direct sum. -/
namespace Lower
variable {S : Type*} (s : S → ℕ)

def Under (n : ℕ) (x : Letters k S) := ∀ i ∈ x.support, s i < n

theorem bounded (x : Letters k S) : ∃ n, Under s n x := by
  refine ⟨x.support.sup s + 1,?_⟩
  exact fun _ h => Nat.lt_succ_of_le (Finset.le_sup h)

theorem bottom {x : Letters k S} (h : Under s 0 x) : x = 0 := by
  ext i
  by_contra e
  exact Nat.not_lt_zero _ (h i (Finsupp.mem_support_iff.mpr e))

variable (M : Letters k S →ₗ[k] Letters k S)

def Leading : Prop := ∀ i, Under s (s i) (M (Finsupp.single i 1) - Finsupp.single i 1)

theorem lowers (h : Leading s M) {n : ℕ} {x : Letters k S} (hx : Under s (n+1) x) :
    Under s n (x - M x) := by
  intro j hj
  by_contra! e
  apply Finsupp.mem_support_iff.mp hj
  let N : Letters k S →ₗ[k] Letters k S := LinearMap.id - M
  change (N x) j = 0
  rw [← Finsupp.sum_single x,map_finsuppSum,Finsupp.sum,Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have u : (M (Finsupp.single i 1) - Finsupp.single i (1:k) : Letters k S) j = 0 := by
    by_contra r
    have z := h i j (Finsupp.mem_support_iff.mpr r)
    have y := hx i hi
    omega
  rw [Finsupp.sub_apply,sub_eq_zero] at u
  have eq : Finsupp.single i (x i) = x i • Finsupp.single i (1:k) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [eq,map_smul,Finsupp.smul_apply]
  change x i • (Finsupp.single i (1:k) - M (Finsupp.single i 1) : Letters k S) j = 0
  rw [Finsupp.sub_apply,u,sub_self,smul_zero]

theorem invert (h : Leading s M) : Function.Bijective M := by
  have i : ∀ (n : ℕ) (x : Letters k S), Under s n x → M x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => exact fun _ hx _ => bottom s hx
    | succ n ih =>
      intro x hx e
      have r := lowers s M h hx
      rw [e,sub_zero] at r
      exact ih x r e
  have j : ∀ (n : ℕ) (x : Letters k S), Under s n x → ∃ y, M y = x := by
    intro n
    induction n with
    | zero => exact fun _ hx => ⟨0,(map_zero M).trans (bottom s hx).symm⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy⟩ := ih _ (lowers s M h hx)
      exact ⟨y+x,by rw [map_add,hy,sub_add_cancel]⟩
  constructor
  · intro x y e
    obtain ⟨n,r⟩ := bounded s (x-y)
    exact sub_eq_zero.mp (i n _ r (by rw [map_sub,e,sub_self]))
  · intro x
    obtain ⟨n,r⟩ := bounded s x
    exact j n x r
end Lower

#print axioms Lower.lowers
#print axioms Lower.invert
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K

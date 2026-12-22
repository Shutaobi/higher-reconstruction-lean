import HigherReconstruction.HHBarCharResidualModels
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}
variable [Fintype J] {B : Blocks T b y w}
local notation "j₀" => (fun _ : J => false)

variable {α : k}

theorem period_mem (d : ℤ) (hx : x ∈ Base k y w o n) :
    uPow k I d • x ∈ Base k y w o (2*d+n) := by
  refine ⟨u_action d hx.1,?_⟩
  intro j hj
  rw [map_smul,hx.2 j hj,smul_zero]

theorem unique_pair {z u v : ordinary k I}
    (ha : α ≠ 0) (hx : x ∈ Base k y w (some i) n) (hz : z ∈ Base k y w (some i) (n-1))
    (hu : u ∈ Base k y w (some i) n) (hv : v ∈ Base k y w (some i) (n-1))
    (h : x + z*generator α i = u + v*generator α i) : x=u ∧ z=v := by
  have e := congrArg (coeffQ α i) h
  rw [extractQ ha hx hz,extractQ ha hu hv] at e
  rw [e,add_left_inj] at h
  exact ⟨h,e⟩

theorem residual_d [CharZero k] (b : I → P k I) (hx : x ∈ Base k y w o n) :
    let E := axes y w o
    delta (baseD E (adapt E b)) x ∈ Base k y w o (n+1) := by
  dsimp only
  rw [Base,body_core] at hx ⊢
  exact core_delta (base_mem (adapted _ _)) hx

namespace Layout
variable (L : Layout B (some i)) (h : α*α = -1)

/-- Literal multiplication on both free U-basis coefficients. -/
theorem coefficients_m (e : p+q=n) (x : (L.oddModel h).c.X p) (z : (L.oddModel h).c.X q) :
    let a := (L.oddModel h).m e x z
    a.1.val = x.1.val * z.1.val + uPow k I 1 • (x.2.val * parity z.2.val) ∧
    a.2.val = x.1.val * z.2.val + x.2.val * parity z.1.val := by
  let a := (L.oddModel h).m e x z
  refine unique_pair (square_root_ne h) a.1.property a.2.property ?_ ?_ (L.odd_m h e x z)
  · refine (Base k y w (some i) n).add_mem ?_ ?_
    · exact e ▸ body_mul x.1.property z.1.property
    · have t := period_mem 1 (body_mul x.2.property (parity_base z.2.property))
      rwa [show 2*(1:ℤ)+(p-1+(q-1)) = n by omega] at t
  · refine (Base k y w (some i) (n-1)).add_mem ?_ ?_
    · have t := body_mul x.1.property z.2.property
      rwa [show p+(q-1)=n-1 by omega] at t
    · have t := body_mul x.2.property (parity_base z.1.property)
      rwa [show p-1+q=n-1 by omega] at t

theorem coefficients_d [CharZero k] (x : (L.oddModel h).c.X n) :
    let a := (L.oddModel h).c.d n x
    let E := axes y w (some i)
    let d := delta (baseD E (adapt E b))
    a.1.val = d x.1.val ∧ a.2.val = d x.2.val := by
  let a := (L.oddModel h).c.d n x
  refine unique_pair (square_root_ne h) a.1.property a.2.property
    (residual_d b x.1.property) ?_ (L.odd_d h x)
  have t := residual_d b x.2.property
  rwa [show n-1+1=n+1-1 by omega] at t

#print axioms coefficients_m
#print axioms coefficients_d
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K

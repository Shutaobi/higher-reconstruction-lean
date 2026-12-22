import HigherReconstruction.HHBarCharCore
import HigherReconstruction.HHBarCharAlgebra
/-! §2.5. Hyperbolic elementary operators in the actual algebra B₀.
The period is not specialized: powers ±1 are honest Laurent coefficients. -/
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

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

def uPow (k I : Type*) [Field k] (d : ℤ) : Target k I :=
  AddMonoidAlgebra.single d 1

theorem u_cancel (k I : Type*) [Field k] :
    uPow k I 1 * uPow k I (-1) = 1 := by
  rw [uPow,uPow,AddMonoidAlgebra.single_mul_single,one_mul,add_neg_cancel]
  rfl

theorem u_action (d : ℤ) (hx : x ∈ good k T n) :
    uPow k I d • x ∈ good k T (2*d+n) := by
  refine ⟨degree.scalar (Mono.single _ _ rfl) hx.1,?_⟩
  intro j hj
  refine ⟨by rw [map_smul,(hx.2 j hj).1,smul_zero],?_⟩
  rw [wipe,change_smul, show eraseL k j (uPow k I d) = uPow k I d by
    rw [uPow,eraseL_single,map_one], (show changeRing I (eraseL k j) x=x from (hx.2 j hj).2)]

def e₁₂ (k : Type*) [Field k] (a r : I) : ordinary k I :=
  c (P k I) a - uPow k I 1 • rise k r

def e₂₁ (k : Type*) [Field k] (r : I) : ordinary k I :=
  uPow k I (-1) • (-c (P k I) r)

def e₁₁ (k : Type*) [Field k] (a r : I) := e₁₂ k a r * e₂₁ k r
def e₂₂ (k : Type*) [Field k] (a r : I) := e₂₁ k r * e₁₂ k a r

theorem good12 (k : Type*) [Field k] (a : I) (hr : r ∉ T) :
    e₁₂ k a r ∈ good k T 1 := by
  refine (good _ _ _).sub_mem (c_good _ _) ?_
  have h : rise k r ∈ good k T (-1) :=
    ⟨axis_grade r,fun j hj => ⟨distinct_rise (by rintro rfl; contradiction),wipe_rise _ _⟩⟩
  simpa only [show (2:ℤ)*1+(-1)=1 by decide] using u_action 1 h

theorem good21 (k : Type*) [Field k] (T : Finset I) (r : I) :
    e₂₁ k r ∈ good k T (-1) :=
  by simpa only [e₂₁,show (2:ℤ)*(-1)+1=(-1) by decide] using u_action (-1) ((good k T 1).neg_mem (c_good T r))

theorem good11 (k : Type*) [Field k] (a : I) (hr : r ∉ T) :
    e₁₁ k a r ∈ good k T 0 := good_mul (good12 k a hr) (good21 k T r)

theorem good22 (k : Type*) [Field k] (a : I) (hr : r ∉ T) :
    e₂₂ k a r ∈ good k T 0 := good_mul (good21 k T r) (good12 k a hr)

theorem closed12 (h : b a=X r) : delta (D b) (e₁₂ k a r)=0 := by
  rw [e₁₂,map_sub,map_smul,D_eq,c,rise,delta_contract,delta_wedge,LinearMap.proj_apply,
    row_axis,column,h]
  have h₁ : uPow k I 1 * coord k r = AddMonoidAlgebra.single 1 (X r : P k I) := by
    rw [uPow,coord,AddMonoidAlgebra.single_mul_single,one_mul,add_zero]
  rw [← h₁,CompletedDiagonalOperators.scalar,CompletedDiagonalOperators.scalar,map_mul]
  exact sub_eq_zero.mpr (Algebra.smul_def _ _).symm

theorem closed21 (h : b r=0) : delta (D b) (e₂₁ k r)=0 := by
  rw [e₂₁,map_smul,map_neg,D_eq,c,delta_contract,LinearMap.proj_apply,column,h,
    AddMonoidAlgebra.single_zero,CompletedDiagonalOperators.scalar,map_zero,neg_zero,smul_zero]

theorem closed11 (ha : b a=X r) (hr : b r=0) : delta (D b) (e₁₁ k a r)=0 := by
  rw [e₁₁,delta_mul,closed12 ha,closed21 hr,zero_mul,mul_zero,zero_add]

theorem closed22 (ha : b a=X r) (hr : b r=0) : delta (D b) (e₂₂ k a r)=0 := by
  rw [e₂₂,delta_mul,closed12 ha,closed21 hr,zero_mul,mul_zero,zero_add]

#print axioms good11
#print axioms closed11
#print axioms closed22

end Hyper
end Axis
end HigherReconstruction.Characteristic.K

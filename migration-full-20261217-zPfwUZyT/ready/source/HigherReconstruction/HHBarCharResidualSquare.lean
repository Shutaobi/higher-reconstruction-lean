import HigherReconstruction.HHBarCharResidualPair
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

/-- The unnormalized odd letter has square −u, not u. This is a
statement in the ambient operator algebra before passing to H*. -/
theorem raw_square (k : Type*) [Field k] (i : I) :
    e₁₂ k i i * e₁₂ k i i = -(uPow k I 1 • (1 : ordinary k I)) := by
  have A := Axis.pair k i
  rw [e₁₂,sub_mul,mul_sub,mul_sub,A.cc,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,A.aa,smul_zero,smul_zero,sub_zero,
    zero_sub,← A.law,smul_add]
  abel

theorem raw_lower (k : Type*) [Field k] (i : I) : lower k i (e₁₂ k i i)=1 := by
  rw [e₁₂,map_sub,map_smul,distinct_wedge,smul_zero,sub_zero,
    lower,delta_apply,(Axis.pair k i).cOdd,Point.negmul,sub_neg_eq_add,add_comm]
  exact (Axis.pair k i).law

theorem fixed_lower {z : ordinary k I} (hz : parity z = -z)
    (h : lower k i z = 0) (e : delta z x = 0) :
    delta z (lower k i x)=0 :=
  Car.common_delta hz (Axis.pair k i).aOdd (Car.lower_closed (Axis.pair k i).aOdd hz h) e

namespace Layout
variable (L : Layout B (some i))
include L

theorem l_ne (j : J) : y j≠i := fun e => L.not_l j (congrArg some e)
theorem r_ne (j : J) : w j≠i := fun e => L.not_r j (congrArg some e)

theorem raw : e₁₂ k i i ∈ part k y w (some i) 1 := by
  refine ⟨⟨(good12 k i (T:=∅) (Finset.notMem_empty i)).1,fun j _ =>
    ⟨adj_12 (L.dual_square rfl j),wipe_12 _ _ _⟩⟩,fun j => ?_⟩
  have e : parity (e₁₂ k i i) = -e₁₂ k i i := by
    rw [parity_twist 1 _ (good12 k i (T:=∅) (Finset.notMem_empty i)).1]
    rfl
  exact ⟨clean_delta (anti12_12 (L.l_ne j) (L.r_ne j).symm) e,
    clean_delta (anti12_21 i (L.r_ne j)).sym e⟩

theorem raw_d : delta (D b) (e₁₂ k i i) = 0 := closed12 (L.square _ rfl)

theorem peel (hx : x ∈ part k y w (some i) n) :
    lower k i x ∈ part k y w (some i) (n-1) := by
  refine ⟨⟨lower_wt i hx.1.1,fun j hj => ?_⟩,fun j => ?_⟩
  · obtain ⟨c,w'⟩ := hx.1.2 j hj
    have d : lower k i (adj k (dual y w (some i)) j x) =
        -adj k (dual y w (some i)) j (lower k i x) :=
      by rw [lower,rise,adj,letter,Car.independent]
    rw [c,map_zero,zero_eq_neg] at d
    exact ⟨d,by rw [wipe_lower,w']⟩
  · have A := Hyper.pair k (B.apart j j)
    refine ⟨fixed_lower A.cOdd ?_ (hx.2 j).1, fixed_lower A.aOdd ?_ (hx.2 j).2⟩
    · rw [e₁₂,map_sub,map_smul,distinct_lower (L.l_ne j).symm,
        distinct_wedge,smul_zero,sub_zero]
    · rw [e₂₁,map_smul,map_neg,distinct_lower (L.r_ne j).symm,neg_zero,smul_zero]

theorem peel_body (hx : x ∈ part k y w (some i) n) :
    lower k i x ∈ body k (axes y w (some i)) (axes y w (some i)) (n-1) := by
  rw [L.body_iff]
  refine ⟨L.peel hx,fun j h => ?_⟩
  rw [Option.some.inj h]
  exact Car.lower_sq _ x

#print axioms raw
#print axioms raw_square
#print axioms peel_body
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K

import HigherReconstruction.HHBarCharResidualSource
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

theorem u_faithful (h : uPow k I 1 • x = 0) : x = 0 := by
  have e := congrArg (fun z : ordinary k I => uPow k I (-1) • z) h
  dsimp only at e
  rw [smul_smul,mul_comm,u_cancel,one_smul,smul_zero] at e
  exact e

theorem u_inv_faithful (h : uPow k I (-1) • x = 0) : x = 0 := by
  have e := congrArg (fun z : ordinary k I => uPow k I 1 • z) h
  dsimp only at e
  rw [smul_smul,u_cancel,one_smul,smul_zero] at e
  exact e

theorem positive (h : g i = some a) :
    adj k g i x = cut k i x + uPow k I 1 • lower k a x := by
  rw [adj,shifted k h,cut,lower,delta_apply,delta_apply,delta_apply,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

theorem negative (i a : I) (x : ordinary k I) :
    delta (e₁₂ k i a) x = cut k i x - uPow k I 1 • lower k a x := by
  rw [e₁₂,cut,lower,delta_apply,delta_apply,delta_apply,sub_mul,mul_sub,
      smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

theorem backward (i : I) (x : ordinary k I) :
    delta (e₂₁ k i) x = uPow k I (-1) • (-cut k i x) := by
  rw [e₂₁,cut,delta_apply,delta_apply,smul_mul_assoc,mul_smul_comm,
      Point.negmul,Point.mulneg]
  simp only [neg_sub,smul_neg,smul_sub]
  abel

theorem left_axis (j : J) : y j ∈ axes y w o :=
  mem_axes.mpr (Or.inl ⟨j,rfl⟩)

theorem right_axis (j : J) : w j ∈ axes y w o :=
  mem_axes.mpr (Or.inr (Or.inl ⟨j,rfl⟩))

theorem square_axis (h : some i = o) : i ∈ axes y w o :=
  mem_axes.mpr (Or.inr (Or.inr h))

namespace Layout
variable (L : Layout B o)
include L

theorem left_fixed (hx : x ∈ part k y w o n) (j : J) :
    cut k (y j) x=0 ∧ lower k (w j) x=0 := by
  have a := (hx.1.2 _ (left_axis j)).1
  rw [adj,bare k (L.first _)] at a
  have c : cut k (y j) x = 0 := a
  have e := (hx.2 j).1
  rw [negative,c,zero_sub,neg_eq_zero] at e
  exact ⟨c,u_faithful e⟩

theorem right_fixed (hx : x ∈ part k y w o n) (j : J) :
    cut k (w j) x=0 ∧ lower k (y j) x=0 := by
  have e := (hx.2 j).2
  rw [backward] at e
  have c := neg_eq_zero.mp (u_inv_faithful e)
  have a := (hx.1.2 _ (right_axis j)).1
  rw [positive (L.second j),c,zero_add] at a
  exact ⟨c,u_faithful a⟩

/-- Exactly the residual body when no square generator is allowed. -/
theorem body_iff : x ∈ body k (axes y w o) (axes y w o) n ↔
    x ∈ part k y w o n ∧ ∀ i, some i=o → lower k i x=0 := by
  constructor
  · rintro ⟨⟨a,h⟩,w'⟩
    refine ⟨⟨⟨a,fun i hi => ⟨?_,(h i hi).2⟩⟩,fun j => ⟨?_,?_⟩⟩,fun i e => w' i (square_axis e)⟩
    · rcases mem_axes.mp hi with ⟨j,rfl⟩ | ⟨j,rfl⟩ | e
      · rw [adj,bare k (L.first j)];exact (h _ hi).1
      · rw [positive (L.second j),(h _ hi).1,w' _ (left_axis j),smul_zero,zero_add]
      · rw [positive (L.last e),(h _ hi).1,w' _ hi,smul_zero,zero_add]
    · rw [negative,(h _ (left_axis j)).1,w' _ (right_axis j),smul_zero,sub_self]
    · rw [backward,(h _ (right_axis j)).1,neg_zero,smul_zero]
  · rintro ⟨h,l⟩
    refine ⟨⟨h.1.1,fun i hi => ⟨?_,(h.1.2 _ hi).2⟩⟩,fun i hi => ?_⟩
    · rcases mem_axes.mp hi with ⟨j,rfl⟩ | ⟨j,rfl⟩ | e
      · exact (L.left_fixed h j).1
      · exact (L.right_fixed h j).1
      · have a := (h.1.2 i hi).1
        rwa [positive (L.last e),l _ e,smul_zero,add_zero] at a
    · rcases mem_axes.mp hi with ⟨j,rfl⟩ | ⟨j,rfl⟩ | e
      · exact (L.right_fixed h j).2
      · exact (L.left_fixed h j).2
      · exact l _ e

end Layout

theorem even_case (L : Layout B none) (n : ℤ) :
    part k y w none n = body k (axes y w none) (axes y w none) n := by
  apply Submodule.ext
  intro z
  rw [L.body_iff]
  exact ⟨fun h => ⟨h,fun _ e => nomatch e⟩,And.left⟩

#print axioms Layout.body_iff
#print axioms even_case


end Residual
end Axis
end HigherReconstruction.Characteristic.K

import HigherReconstruction.HHBarCharBodyD
import HigherReconstruction.HHBarCharResidualClifford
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

theorem erased_splits (hb : Splits F b) (S : Finset I) : Splits (FormalCoordinateErasure.erase S F) (adapt S b) := by
  have e := congrArg (FormalCoordinateErasure.erase S) hb
  rw [map_sum] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  rw [map_mul,erase_X,adapt]
  split_ifs <;> simp

theorem erased_square [CharZero k] (hb : Splits F b) (S : Finset I) :
    baseD S (adapt S b) * baseD S (adapt S b) =
      CompletedDiagonalOperators.scalar (AddMonoidAlgebra.single 1 (FormalCoordinateErasure.erase S F)) := by
  rw [base_sq (adapted S b),D_square _ (erased_splits hb S)]

namespace Polarized
variable (A : Polarized g T b)
include A

theorem erased (h : S ⊆ T) (j : I) :
    FormalCoordinateErasure.erase S (b j) = b j - ∑ i ∈ S, if g i = some j then X i else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [FormalCoordinateErasure.erase, show FormalCoordinateErasure.mask (R:=k) (∅ : Finset I) = 1 from funext (fun _ => by simp [FormalCoordinateErasure.mask]),
      rescale_one]
  | @insert i S hi ih =>
    rw [erase_insert,A i (h (Finset.mem_insert_self _ _)),map_sub,
      ih ((Finset.subset_insert _ _).trans h),Finset.sum_insert hi]
    by_cases e : g i = some j
    · rw [if_pos e,erase_X,if_neg hi]
      abel
    · rw [if_neg e,map_zero,sub_zero,zero_add]

theorem total_col :
    column (fun j => FormalCoordinateErasure.erase T (b j)) = column b - ∑ i ∈ T, coord k i • jet k (g i) := by
  funext j
  rw [column,Pi.sub_apply,Finset.sum_apply,A.erased (Finset.Subset.refl _) j]
  simp only [Pi.smul_apply,smul_eq_mul,jet_axis,column]
  let a : P k I →+ Target k I := AddMonoidAlgebra.singleAddHom (1 : ℤ)
  exact (map_sub a (b j) (∑ i ∈ T, if g i = some j then X i else 0)).trans
    (congrArg (a (b j) - ·) (map_sum a (fun i => if g i = some j then X i else 0) T))

end Polarized

namespace Layout
variable (L : Layout B o)
include L

theorem adapt_at : adapt (axes y w o) b = fun j => FormalCoordinateErasure.erase (axes y w o) (b j) := by
  funext j
  rw [adapt]
  split
  · rename_i hj
    rcases mem_axes.mp hj with ⟨a,rfl⟩ | ⟨a,rfl⟩ | e
    · rw [B.col,erase_X,if_pos (right_axis a)]
    · rw [B.zero,map_zero]
    · rw [L.square j e,erase_X,if_pos (square_axis e)]
  · rfl

theorem separate :
    D b = baseD (axes y w o) (adapt (axes y w o) b) +
      ∑ i ∈ axes y w o, coord k i • letter k (dual y w o) i := by
  rw [L.adapt_at,baseD,D_eq,D_eq,L.polarized.total_col]
  simp only [tailD,letter,factorization,c,map_sub,map_sum,map_smul,smul_add,
    Finset.sum_add_distrib]
  abel

theorem delta_base (hx : x ∈ part k y w o n) :
    delta (D b) x = delta (baseD (axes y w o) (adapt (axes y w o) b)) x := by
  have e : (∑ i ∈ axes y w o, coord k i • letter k (dual y w o) i) * x =
      parity x * (∑ i ∈ axes y w o, coord k i • letter k (dual y w o) i) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := (hx.1.2 i hi).1
    rw [adj,delta_apply,sub_eq_zero] at h
    rw [smul_mul_assoc,mul_smul_comm,h]
  rw [L.separate,delta_apply,delta_apply,add_mul,mul_add,e]
  abel

#print axioms erased_square
#print axioms separate
#print axioms delta_base
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K

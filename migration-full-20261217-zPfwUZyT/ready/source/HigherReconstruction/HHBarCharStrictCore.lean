import HigherReconstruction.HHBarCharBodyD
import HigherReconstruction.HHBarCharStrict

/-!
An arbitrary homogeneous Laurent polynomial in the omitted contractions
is a strict cycle in the smaller algebra, not merely central in cohomology.
-/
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

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

variable {u : End k I}

theorem section_cut (hu : u ∈ central k T) (i : I) : cut k i (includeC k I u) = 0 := by
  unfold central at hu
  unfold cut
  induction hu using Algebra.adjoin_induction with
  | mem _ hu =>
    obtain ⟨j,_,rfl⟩ := hu
    rw [includeC,change_take]
    exact distinct_c j i
  | algebraMap r =>
    change delta _ (changeRing I (residueSection k I) (scalar r)) = 0
    rw [change_scalar,delta_scalar]
  | add _ _ _ _ h g => rw [map_add,map_add,h,g,add_zero]
  | mul _ _ _ _ h g => rw [map_mul,delta_mul,h,g,zero_mul,mul_zero,add_zero]

theorem section_good (hu : u ∈ central k T) (hw : wt n u) :
    includeC k I u ∈ good k T n :=
  ⟨includeC_wt hw,fun i _ => ⟨section_cut hu i,wipe_include i u⟩⟩

local notation "sigma" => CompletedDiagonalOperators.parity

theorem section_super (hu : u ∈ central k T) (hx : x ∈ good k T p) :
    includeC k I u * x = x *
      (if p%2=0 then includeC k I u else sigma (includeC k I u)) := by
  unfold central at hu
  induction hu using Algebra.adjoin_induction with
  | mem _ hu =>
    obtain ⟨j,hj,rfl⟩ := hu
    rw [includeC,change_take]
    change c (P k I) j * x = x * (if p%2=0 then _ else _)
    rw [super_letter hj hx,Residual.take,parity_contract]
    unfold DiagonalWeights.twist
    split
    · rfl
    · rw [Point.negmul,Point.mulneg]
  | algebraMap r =>
    change changeRing I (residueSection k I) (scalar r) * x = x *
      (if p%2=0 then changeRing I (residueSection k I) (scalar r)
        else sigma (changeRing I (residueSection k I) (scalar r)))
    rw [change_scalar,scalar,AlgHom.commutes,ite_self,Algebra.commutes]
  | add _ _ _ _ h j =>
    rw [map_add,add_mul,h,j,map_add]
    split <;> rw [mul_add]
  | mul _ _ _ _ h j =>
    rw [map_mul,mul_assoc,j,← mul_assoc,h,mul_assoc,map_mul]
    split <;> rfl

theorem section_sign (hu : u ∈ central k T) (hw : wt n u) (hx : x ∈ good k T p) :
    includeC k I u * x = koszulSign k (n*p) • (x * includeC k I u) := by
  rw [section_super hu hx,parity_twist n _ (includeC_wt hw)]
  unfold DiagonalWeights.twist koszulSign
  rw [Int.mul_emod n p 2]
  have h (z : ordinary k I) : (-1:k) • z = -z := neg_one_smul k z
  rcases (show p%2=0 ∨ p%2=1 by omega) with e|e
  · rw [if_pos e,e,mul_zero,Int.zero_emod,if_pos rfl,one_smul]
  · rw [if_neg (by omega),e,mul_one,Int.emod_emod]
    split
    · rw [one_smul]
    · rw [Point.mulneg,h]

#print axioms section_good
#print axioms section_sign
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K

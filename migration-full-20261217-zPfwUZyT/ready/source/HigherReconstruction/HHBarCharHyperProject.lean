import HigherReconstruction.HHBarCharHyperBlocks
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

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

include B in
theorem entry (s : J → Bool) (j : J) :
    chooseE k (s j) (y j) (w j) ∈ good k T 0 ∧
    delta (D b) (chooseE k (s j) (y j) (w j)) = 0 := by
  cases s j
  · exact ⟨good11 _ _ (B.off j),closed11 (B.col j) (B.zero j)⟩
  · exact ⟨good22 _ _ (B.off j),closed22 (B.col j) (B.zero j)⟩

theorem clean (s : J → Bool) (S : Finset J) :
    B.cut s S ∈ good k T 0 ∧ delta (D b) (B.cut s S) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [B.empty]
    exact ⟨good_one T,by rw [delta_apply,map_one,mul_one,one_mul,sub_self]⟩
  | @insert i S h ih =>
    rw [B.cut_insert s h]
    refine ⟨good_mul (B.entry s i).1 ih.1,?_⟩
    rw [delta_mul,(B.entry s i).2,ih.2,zero_mul,mul_zero,zero_add]

theorem cut_idem (s : J → Bool) (S : Finset J) : B.cut s S * B.cut s S = B.cut s S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [B.empty,mul_one]
  | @insert i S hi ih =>
    have c : Commute (chooseE k (s i) (y i) (w i)) (B.cut s S) :=
      Finset.noncommProd_commute _ _ _ _
        (fun j hj => B.commute s s (by rintro rfl; exact hi hj))
    rw [B.cut_insert s hi,mul_assoc,← mul_assoc (B.cut s S),← c.eq,
      mul_assoc,ih,← mul_assoc,Hyper.idempotent k (B.apart _ _)]

variable [Fintype J]
theorem good_project (s : J → Bool) : B.project s ∈ good k T 0 := (B.clean s _).1
theorem closed (s : J → Bool) : delta (D b) (B.project s) = 0 := (B.clean s _).2
theorem idem (s : J → Bool) : B.project s * B.project s = B.project s := B.cut_idem s _

theorem orthogonal {s t : J → Bool} (e : s ≠ t) : B.project s * B.project t=0 := by
  classical
  obtain ⟨i,h⟩ : ∃ i, s i ≠ t i := not_forall.mp (fun g => e (funext g))
  rw [project,project,B.take_right s i (Finset.mem_univ _),B.take_left t i (Finset.mem_univ _),
    mul_assoc,← mul_assoc (chooseE _ _ _ _), Hyper.orthogonal k (B.apart i i) h,zero_mul,mul_zero]

theorem kill21 (s : J → Bool) (i : J) (h : s i=true) : e₂₁ k (w i) * B.project s = 0 := by
  classical
  rw [project,B.take_left s i (Finset.mem_univ _),h,
    show chooseE k true (y i) (w i) = e₂₁ k (w i) * e₁₂ k (y i) (w i) from rfl,
    ← mul_assoc,← mul_assoc,nil₂₁,zero_mul,zero_mul]

theorem kill12 (s : J → Bool) (i : J) (h : s i=false) : e₁₂ k (y i) (w i) * B.project s = 0 := by
  classical
  rw [project,B.take_left s i (Finset.mem_univ _),h,
    show chooseE k false (y i) (w i) = e₁₂ k (y i) (w i)* e₂₁ k (w i) from rfl,
    ← mul_assoc,← mul_assoc,nil₁₂ (B.apart i i),zero_mul,zero_mul]

theorem on_vacuum (k : Type*) [Field k] (a r : I) : e₂₂ k a r 1 = 1 := by
  have e : c (P k I) r 1 = 0 := CliffordAlgebra.contractLeft_one 0 _
  have h : e₂₁ k r 1 = 0 := by
    rw [e₂₁,LinearMap.smul_apply,LinearMap.neg_apply,e,neg_zero,smul_zero]
  have l := DFunLike.congr_fun (complete k a r) 1
  rw [LinearMap.add_apply,e₁₁,Module.End.mul_apply,h,map_zero,zero_add] at l
  exact l

theorem vacuum : B.project (fun _ => true) 1 = 1 := by
  classical
  unfold project
  generalize (Finset.univ : Finset J) = S
  induction S using Finset.induction_on with
  | empty => rw [B.empty];rfl
  | insert i S h ih =>
    rw [B.cut_insert _ h,Module.End.mul_apply,ih]
    exact on_vacuum k (y i) (w i)

#print axioms idem
#print axioms orthogonal
#print axioms kill21
#print axioms vacuum
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K

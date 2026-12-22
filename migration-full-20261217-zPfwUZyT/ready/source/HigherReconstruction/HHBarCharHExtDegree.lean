import HigherReconstruction.HHBarCharHExtFirst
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

theorem section_add (f g : I → k) : sectionOne (f+g) = sectionOne f + sectionOne g := by
  simp only [sectionOne,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem section_single (i : I) (a : k) : sectionOne (Pi.single i a) = a • theta k i := by
  rw [sectionOne,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj;rw [Pi.single_eq_of_ne hj,zero_smul]
  · simp

theorem letter_nil (i : I) : IsNilpotent (theta k i) :=
  (wedge_nil_iff _).mpr (aug_ι _)

theorem approximate (i : I) {y : Exterior k I} (hy : y ∈ piece k I 0) :
    theta k i * y - sectionOne (Pi.single i (aug y 0)) ∈ square k (Exterior k I) := by
  have h : IsNilpotent (y - aug y • 1) := by
    rw [wedge_nil_iff,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
  have t := times (k:=k) (letter_nil i) h
  rw [mul_sub,mul_smul_comm,mul_one] at t
  rw [section_single,← IsScalarTower.algebraMap_smul (Periodic k) (aug y 0) (theta k i),
    ← aug_constant hy]
  exact t

theorem low {x : Exterior k I} (hx : x ∈ piece k I n) :
    (n=1 → ∃ f : I → k, x - sectionOne f ∈ square k (Exterior k I)) ∧
    (n=0 → x - aug x • 1 ∈ square k (Exterior k I)) := by
  suffices w : x ∈ piece k I n ∧
      (n=1 → ∃ f : I → k, x - sectionOne f ∈ square k (Exterior k I)) ∧
      (n=0 → x - aug x • 1 ∈ square k (Exterior k I)) from w.2
  refine induction (fun m y => y ∈ piece k I m ∧
      (m=1 → ∃ f : I → k, y - sectionOne f ∈ square k (Exterior k I)) ∧
      (m=0 → y - aug y • 1 ∈ square k (Exterior k I))) ?_ ?_ ?_ hx
  · intro m a ha
    refine ⟨piece_laurent ha,?_,?_⟩
    · intro e
      refine ⟨0,?_⟩
      rw [ha.odd_zero (by omega),map_zero,show sectionOne (0:I → k)=0 by simp [sectionOne],sub_zero]
      exact Submodule.zero_mem _
    · intro _
      rw [AlgHom.commutes,Algebra.algebraMap_self_apply,Algebra.smul_def,mul_one,sub_self]
      exact Submodule.zero_mem _
  · rintro m u v ⟨hu,gu,tu⟩ ⟨hv,gv,tv⟩
    refine ⟨Submodule.add_mem _ hu hv,?_,?_⟩
    · intro e
      obtain ⟨f,hf⟩ := gu e
      obtain ⟨g,hg⟩ := gv e
      refine ⟨f+g,?_⟩
      rw [section_add,add_sub_add_comm]
      exact Submodule.add_mem _ hf hg
    · intro e
      rw [map_add,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ (tu e) (tv e)
  · rintro m i y ⟨hy,_,_⟩
    refine ⟨?_,?_,?_⟩
    · have e := piece_mul (theta_one i) hy
      rwa [show 1+(m-1)=m by omega] at e
    · intro e
      rw [e,sub_self] at hy
      exact ⟨_,approximate i hy⟩
    · intro e
      rw [map_mul,theta,aug_ι,zero_mul,zero_smul,sub_zero]
      exact times (letter_nil i) ((wedge_nil_iff _).mpr (odd_aug hy (by omega)))

theorem even_kernel (x : Exterior k I) (hx : x ∈ piece k I 1) :
    first k I x=0 ↔ x ∈ square k (Exterior k I) := by
  refine ⟨fun e => ?_,first_kill⟩
  obtain ⟨f,hf⟩ := (low hx).1 rfl
  have h := first_kill hf
  rw [map_sub,section_value,e,zero_sub,neg_eq_zero] at h
  rwa [h,show sectionOne (0:I → k)=0 by simp [sectionOne],sub_zero] at hf

theorem zero_square {x : Exterior k I} (hx : x ∈ piece k I 0) (h : aug x=0) :
    x ∈ square k (Exterior k I) := by
  have e := (low hx).2 rfl
  rwa [h,zero_smul,sub_zero] at e

def evenTangent (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Tangent (piece k I 1) ≃ₗ[k] (I → k) :=
  recognize _ _ even_kernel (fun f => ⟨sectionOne f,section_grade f,section_value f⟩)

theorem even_rank :
    Module.finrank k (Tangent (piece k I 1)) = Fintype.card I :=
  (evenTangent k I).finrank_eq.trans (Module.finrank_pi k)

#print axioms even_rank
#print axioms even_kernel
#print axioms zero_square
end HExt
end HigherReconstruction.Characteristic.K

import HigherReconstruction.DiagonalPositiveTjurina
import HigherReconstruction.DiagonalPositiveRing

/-! # Honest quotient-level ring map H⁰(Koszul) → Tjurina(F) -/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k]

open LaurentEvaluateOne

theorem residue_boundary {n : ℤ} {x : (complex F).X n}
    (h : x ∈ boundaries (complex F) n) : residue F x.val = 0 := by
  obtain ⟨t,rfl⟩ : ∃ t : ℤ,n=t+1 := ⟨n-1,by omega⟩
  obtain ⟨z,rfl⟩ := (boundary_at _).mp h
  exact residue_d F z.val

def drop (x : A F) : T F := residue F (pick (complex F) 0 x).val.val

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem drop_cls (x : Z F) : drop F (cls0 F x) = residue F x.val.val := by
  have h := residue_boundary F ((cls_eq _ _).mp (cls_pick (cls0 F x)))
  change residue F ((pick (complex F) 0 (cls0 F x)).val.val-x.val.val) = 0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

def quotient : A F →+* T F where
  toFun := drop F
  map_zero' := by
    rw [← map_zero (cls0 F),drop_cls]
    exact map_zero (residue F)
  map_one' := by
    change drop F (cls0 F (oneCycle F)) = 1
    rw [drop_cls]
    exact map_one (residue F)
  map_add' x y := by
    obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts (complex F) 0).mkQ_surjective y
    rw [← map_add,drop_cls,drop_cls,drop_cls]
    exact map_add (residue F) x.val.val y.val.val
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts (complex F) 0).mkQ_surjective y
    rw [cls_mul,drop_cls,drop_cls,drop_cls]
    exact map_mul (residue F) x.val.val y.val.val

theorem quotient_cls (x : Z F) :
    quotient F (cls0 F x) = Ideal.Quotient.mk (contact F) (vacuum k I x.val.val) := drop_cls F x

omit [CharZero k] [Fintype I] in
theorem aug_degree {n : ℤ} {x : targetExt k I} (h : Form (Axis k I) n x) :
    Mono n (aug x) := by
  obtain ⟨r,h⟩ := h
  induction h with
  | one => rw [map_one]; exact Mono.one
  | zero => rw [map_zero]; exact Mono.zero _
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul hc _ i => rw [map_smul,smul_eq_mul]; exact hc.mul i
  | wedge _ _ _ => rw [map_mul,aug_ι,zero_mul]; exact Mono.zero _
  | more _ i => exact i

theorem vacuum_exact (x : Z F) :
    aug x.val.val = AddMonoidAlgebra.single 0 (vacuum k I x.val.val) := by
  have h := aug_degree (show Form (Axis k I) 0 x.val.val from x.val.property)
  change aug x.val.val = AddMonoidAlgebra.single 0 (evalOne _ (aug x.val.val))
  rw [h.pack,evalOne_single]
  rfl

#print axioms quotient
#print axioms vacuum_exact
end
end HigherReconstruction.DiagonalZero

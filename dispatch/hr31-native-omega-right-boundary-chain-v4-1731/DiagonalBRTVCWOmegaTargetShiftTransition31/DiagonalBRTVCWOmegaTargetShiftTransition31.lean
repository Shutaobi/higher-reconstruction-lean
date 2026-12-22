import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftFixed31
import HigherReconstruction.DiagonalBRTVCWOmegaPrependNaturality

/-! The true Ω-stage transition prepends a suspended letter with the
total-degree sign. Shifting target flips that sign, corrected exactly
by the additional (-1)^t of the signed target unshift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open BoundedCoh (shiftOne31 castComponent)
open BoundedSingularStage (Carrier idx stageCast transitionStage transitionLinear)
open BoundedSingularInternal (move post_idx)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open OmegaCofaceNaturality (prepend_post_stage)
open GenericRaw (prepend eps eps_succ)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem shiftTarget_unsigned_transition31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    transitionStage k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) =
      -shiftTargetRows31 k A B q (t+1) (transitionStage k (A:=A) (B:=shiftOne31 B) q t a) := by
  funext p i
  cases p with
  | zero =>
    change 0 = -((targetShiftTerm31 k B q 0 (t+1) i).comp 0)
    rw [LinearMap.comp_zero, neg_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    have hprep :
        prepend k (M:=A.term i) (N:=B.term (idx (q+1) p t i)) p t
            ((targetShiftTerm31 k B q p t i).comp (a p i)) =
          (move k B (t+1) (post_idx q p t i)).comp
            (prepend k (M:=A.term i) (N:=(shiftOne31 B).term (idx q p t i)) p t (a p i)) :=
      by
        simpa only [targetShiftTerm31, move] using
          (prepend_post_stage k (M:=A.term i) (N:=(shiftOne31 B).term (idx q p t i))
            (T:=B.term (idx (q+1) p t i)) p t (castComponent B (post_idx q p t i)) (a p i))
    change exteriorSign k (q+1) • stageCast k B (q+1) p t i
      (prepend k (M:=A.term i) (N:=B.term (idx (q+1) p t i)) p t
        ((targetShiftTerm31 k B q p t i).comp (a p i)) x) =
      -(targetShiftTerm31 k B q (p+1) (t+1) i (exteriorSign k q •
        stageCast k (shiftOne31 B) q p t i
          (prepend k (M:=A.term i) (N:=(shiftOne31 B).term (idx q p t i)) p t (a p i) x)))
    rw [hprep, LinearMap.comp_apply, stageCast_targetShift31, map_smul, exterior_sign_succ, neg_smul]
    rfl

theorem shiftTarget_transition31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    transitionLinear k (A:=A) (B:=B) (q+1) t (shiftTargetLinear31 k A B q t a) =
      shiftTargetLinear31 k A B q (t+1) (transitionLinear k (A:=A) (B:=shiftOne31 B) q t a) := by
  change transitionLinear k (A:=A) (B:=B) (q+1) t (eps k t • shiftTargetRows31 k A B q t a) =
    eps k (t+1) • shiftTargetRows31 k A B q (t+1) (transitionStage k (A:=A) (B:=shiftOne31 B) q t a)
  rw [map_smul]
  have hh := shiftTarget_unsigned_transition31 k q t a
  change transitionLinear k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) =
    -shiftTargetRows31 k A B q (t+1) (transitionStage k (A:=A) (B:=shiftOne31 B) q t a) at hh
  rw [hh, eps_succ, neg_smul, smul_neg]

#print axioms shiftTarget_unsigned_transition31
#print axioms shiftTarget_transition31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end

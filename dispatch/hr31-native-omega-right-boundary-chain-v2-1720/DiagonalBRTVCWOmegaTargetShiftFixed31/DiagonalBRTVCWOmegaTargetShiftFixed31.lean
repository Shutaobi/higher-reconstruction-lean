import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftCore31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality

/-! The degree +1 target unshift on the original fixed-stage Hom.
Its two differential terms anticommute with the unshift. The later
signed transition uses an additional (-1)^t at target Ω-stage t. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open BoundedCoh (shiftOne31 castComponent)
open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (post_idx internalStage internalStage_apply)
open BoundedSingularExterior (exteriorStage exteriorCast)
open BoundedInternalSquare (sign_succ)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open GenericTensorDescend (coface)
open OmegaCofaceNaturality (coface_post_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def shiftTargetRows31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ)
    (a : Carrier k A (shiftOne31 B) t q) : Carrier k A B t (q+1) :=
  fun p i => (targetShiftTerm31 k B q p t i).comp (a p i)

def shiftTargetUnsigned31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) :
    Carrier k A (shiftOne31 B) t q →ₗ[k] Carrier k A B t (q+1) where
  toFun := shiftTargetRows31 k A B q t
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (targetShiftTerm31 k B q p t i).map_add (a p i x) (b p i x)
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (targetShiftTerm31 k B q p t i).map_smul c (a p i x)

theorem shiftTarget_internal31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    internalStage k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) =
      -shiftTargetRows31 k A B (q+1) t (internalStage k (A:=A) (B:=shiftOne31 B) q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [Pi.neg_apply, LinearMap.neg_apply, internalStage_apply, shiftTargetRows31,
    LinearMap.comp_apply, map_sub, map_smul]
  rw [postD_targetShift31, preCast_targetShift31, sign_succ, neg_smul]
  abel

theorem shiftTarget_exterior31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    exteriorStage k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) =
      -shiftTargetRows31 k A B (q+1) t (exteriorStage k (A:=A) (B:=shiftOne31 B) q t a) := by
  funext p i
  cases p with
  | zero =>
    change 0 = -((targetShiftTerm31 k B (q+1) 0 t i).comp 0)
    rw [LinearMap.comp_zero, neg_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    have hco :
        coface k R (A.term i) (N:=B.term (idx (q+1) p t i)) p t
            ((targetShiftTerm31 k B q p t i).comp (a p i)) =
          (targetShiftTerm31 k B q p t i).comp
            (coface k R (A.term i) (N:=(shiftOne31 B).term (idx q p t i)) p t (a p i)) :=
      by
        simpa only [targetShiftTerm31, BoundedSingularInternal.move] using
          (coface_post_stage k (M:=A.term i) (N:=(shiftOne31 B).term (idx q p t i))
            (T:=B.term (idx (q+1) p t i)) p t (castComponent B (post_idx q p t i)) (a p i))
    change exteriorSign k (q+1) • exteriorCast k B (q+1) p t i
      (coface k R (A.term i) (N:=B.term (idx (q+1) p t i)) p t
        ((targetShiftTerm31 k B q p t i).comp (a p i)) x) =
      -(targetShiftTerm31 k B (q+1) (p+1) t i (exteriorSign k q •
        exteriorCast k (shiftOne31 B) q p t i
          (coface k R (A.term i) (N:=(shiftOne31 B).term (idx q p t i)) p t (a p i) x)))
    rw [hco, LinearMap.comp_apply, exteriorCast_targetShift31, map_smul, exterior_sign_succ, neg_smul]

theorem shiftTarget_unsigned_d31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    stageDifferential k (A:=A) (B:=B) (q+1) t (shiftTargetUnsigned31 k A B q t a) =
      -(shiftTargetUnsigned31 k A B (q+1) t (stageDifferential k (A:=A) (B:=shiftOne31 B) q t a)) := by
  change internalStage k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) +
      exteriorStage k (A:=A) (B:=B) (q+1) t (shiftTargetRows31 k A B q t a) =
    -(shiftTargetUnsigned31 k A B (q+1) t
       (internalStage k (A:=A) (B:=shiftOne31 B) q t a + exteriorStage k (A:=A) (B:=shiftOne31 B) q t a))
  rw [shiftTarget_internal31, shiftTarget_exterior31, map_add, neg_add]
  rfl

def shiftTargetLinear31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) :
    Carrier k A (shiftOne31 B) t q →ₗ[k] Carrier k A B t (q+1) :=
  GenericRaw.eps k t • shiftTargetUnsigned31 k A B q t

theorem shiftTarget_fixed_d31 (q : ℤ) (t : ℕ) (a : Carrier k A (shiftOne31 B) t q) :
    stageDifferential k (A:=A) (B:=B) (q+1) t (shiftTargetLinear31 k A B q t a) =
      -(shiftTargetLinear31 k A B (q+1) t (stageDifferential k (A:=A) (B:=shiftOne31 B) q t a)) := by
  simp only [shiftTargetLinear31, LinearMap.smul_apply, map_smul, shiftTarget_unsigned_d31, smul_neg]

#print axioms shiftTarget_internal31
#print axioms shiftTarget_exterior31
#print axioms shiftTarget_unsigned_d31
#print axioms shiftTarget_fixed_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end

import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftSlot31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality
import HigherReconstruction.DiagonalBRTVCWOmegaPrependNaturality

/-! Actual degree +1 source shift. On arity p its sign is (-1)^p,
not the (-1)^t of the degree +1 target action. As a right action of a
closed odd ordinary arrow this commutes with the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open BoundedCoh (shiftOne31 castComponent)
open BoundedSingularStage (Carrier idx stageCast transitionLinear transitionStage)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (pre_idx preCast move postD internalStage)
open BoundedSourceTensor (sourceD)
open BoundedSingularExterior (exteriorCast exteriorStage)
open BoundedInternal (internalSign)
open BoundedInternalSquare (sign_succ)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open OmegaCofaceNaturality (coface_post_stage prepend_post_stage)
open GenericTensorDescend (coface)
open GenericRaw (eps eps_succ prepend)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {B C : BoundedCoh R}

def shiftSourceRows31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ)
    (a : Carrier k B C t q) : Carrier k (shiftOne31 B) C t (q+1) :=
  fun p i => eps k p • (preCast k C q p t i).comp (a p (i+1))

def shiftSourceLinear31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ) :
    Carrier k B C t q →ₗ[k] Carrier k (shiftOne31 B) C t (q+1) where
  toFun := shiftSourceRows31 k B C q t
  map_add' a b := by
    funext p i
    simp only [shiftSourceRows31, Pi.add_apply, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    funext p i
    simp only [shiftSourceRows31, Pi.smul_apply, LinearMap.comp_smul, smul_smul]
    rw [mul_comm (eps k p) c]
    rfl

private theorem sourceShift_odd_sign31 {V : Type u} [AddCommGroup V] [Module k V]
    (s : k) (p : ℕ) (z : V) : (-s) • (eps k p • z) = eps k (p+1) • (s • z) := by
  rw [eps_succ, neg_smul, neg_smul]
  exact congrArg Neg.neg (smul_comm s (eps k p) z)

theorem shiftSource_internal31 (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    internalStage k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceRows31 k B C q t a) =
      shiftSourceRows31 k B C (q+1) t (internalStage k (A:=B) (B:=C) q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  change postD k C (q+1) p t i (eps k p • preCast k C q p t i (a p (i+1) x)) -
      internalSign k (q+1) p • preCast k C (q+1) p t i
        (eps k p • preCast k C q p t (i+1) (a p (i+1+1) (sourceD k (shiftOne31 B) p i x))) =
    eps k p • preCast k C (q+1) p t i
      (postD k C q p t (i+1) (a p (i+1) x) -
        internalSign k q p • preCast k C q p t (i+1) (a p (i+1+1) (sourceD k B p (i+1) x)))
  have hD : sourceD k (shiftOne31 B) p i x = -(sourceD k B p (i+1) x) :=
    (LinearMap.congr_fun (sourceD_shiftOne31 k B p i) x).trans (by rfl)
  rw [map_smul, postD_sourceShift31, hD, sign_succ]
  simp only [map_neg, map_smul, neg_smul, smul_neg, neg_neg, map_sub, smul_sub]
  rw [smul_comm (internalSign k q p) (eps k p)]

theorem shiftSource_exterior31 (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    exteriorStage k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceRows31 k B C q t a) =
      shiftSourceRows31 k B C (q+1) t (exteriorStage k (A:=B) (B:=C) q t a) := by
  funext p i
  cases p with
  | zero =>
    change 0 = eps k 0 • (preCast k C (q+1) 0 t i).comp 0
    rw [LinearMap.comp_zero, smul_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    have hco :
        coface k R ((shiftOne31 B).term i) (N:=C.term (idx (q+1) p t i)) p t
            ((preCast k C q p t i).comp (a p (i+1))) =
          (preCast k C q p t i).comp
            (coface k R (B.term (i+1)) (N:=C.term (idx q p t (i+1))) p t (a p (i+1))) :=
      by
        simpa only [preCast, move] using
          (coface_post_stage k (M:=(shiftOne31 B).term i) (N:=C.term (idx q p t (i+1)))
            (T:=C.term (idx (q+1) p t i)) p t (castComponent C (pre_idx q p t i)) (a p (i+1)))
    change exteriorSign k (q+1) • exteriorCast k C (q+1) p t i
        (coface k R ((shiftOne31 B).term i) (N:=C.term (idx (q+1) p t i)) p t
          (eps k p • (preCast k C q p t i).comp (a p (i+1))) x) =
      eps k (p+1) • preCast k C (q+1) (p+1) t i (exteriorSign k q •
        exteriorCast k C q p t (i+1)
          (coface k R (B.term (i+1)) (N:=C.term (idx q p t (i+1))) p t (a p (i+1)) x))
    simp only [map_smul, LinearMap.smul_apply, hco, LinearMap.comp_apply,
      exteriorCast_sourceShift31, exterior_sign_succ]
    exact sourceShift_odd_sign31 k (exteriorSign k q) p _

theorem shiftSource_fixed_d31 (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    stageDifferential k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceLinear31 k B C q t a) =
      shiftSourceLinear31 k B C (q+1) t (stageDifferential k (A:=B) (B:=C) q t a) := by
  change internalStage k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceRows31 k B C q t a) +
      exteriorStage k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceRows31 k B C q t a) =
    shiftSourceLinear31 k B C (q+1) t (internalStage k (A:=B) (B:=C) q t a + exteriorStage k (A:=B) (B:=C) q t a)
  rw [shiftSource_internal31, shiftSource_exterior31, map_add]
  rfl

theorem shiftSource_transition31 (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    transitionLinear k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceLinear31 k B C q t a) =
      shiftSourceLinear31 k B C q (t+1) (transitionLinear k (A:=B) (B:=C) q t a) := by
  change transitionStage k (A:=shiftOne31 B) (B:=C) (q+1) t (shiftSourceRows31 k B C q t a) =
    shiftSourceRows31 k B C q (t+1) (transitionStage k (A:=B) (B:=C) q t a)
  funext p i
  cases p with
  | zero =>
    change 0 = eps k 0 • (preCast k C q 0 (t+1) i).comp 0
    rw [LinearMap.comp_zero, smul_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    have hh :
        prepend k (M:=(shiftOne31 B).term i) (N:=C.term (idx (q+1) p t i)) p t
            ((preCast k C q p t i).comp (a p (i+1))) =
          (move k C (t+1) (pre_idx q p t i)).comp
            (prepend k (M:=B.term (i+1)) (N:=C.term (idx q p t (i+1))) p t (a p (i+1))) :=
      by
        simpa only [preCast, move] using
          (prepend_post_stage k (M:=(shiftOne31 B).term i) (N:=C.term (idx q p t (i+1)))
            (T:=C.term (idx (q+1) p t i)) p t (castComponent C (pre_idx q p t i)) (a p (i+1)))
    change exteriorSign k (q+1) • stageCast k C (q+1) p t i
         (prepend k (M:=(shiftOne31 B).term i) (N:=C.term (idx (q+1) p t i)) p t
           (eps k p • (preCast k C q p t i).comp (a p (i+1))) x) =
      eps k (p+1) • preCast k C q (p+1) (t+1) i (exteriorSign k q •
        stageCast k C q p t (i+1)
          (prepend k (M:=B.term (i+1)) (N:=C.term (idx q p t (i+1))) p t (a p (i+1)) x))
    simp only [map_smul, LinearMap.smul_apply, hh, LinearMap.comp_apply,
      stageCast_sourceShift31, exterior_sign_succ]
    exact sourceShift_odd_sign31 k (exteriorSign k q) p _

#print axioms shiftSource_internal31
#print axioms shiftSource_exterior31
#print axioms shiftSource_fixed_d31
#print axioms shiftSource_transition31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end

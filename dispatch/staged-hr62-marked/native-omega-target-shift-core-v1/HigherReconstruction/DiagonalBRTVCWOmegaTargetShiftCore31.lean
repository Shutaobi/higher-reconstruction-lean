import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior

/-! The actual target shift on each normalized Ω carrier is the original
native B[1] of BoundedCoh.shiftOne31. This checks the three transports
needed before incorporating the genuine signs in the grading. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open BoundedCoh (shiftOne31)
open BoundedSingularStage (idx stageCast transition_index)
open BoundedSingularInternal (move move_refl move_comp omegaD_move post_idx pre_idx postD preCast)
open BoundedSingularExterior (exteriorCast exterior_index)
open BoundedOmegaDifferential (omegaD)
open BoundedSourceTensor (sourceD)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def targetShiftTerm31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k ((shiftOne31 B).term (idx q p t i)) t →ₗ[k] stage k (B.term (idx (q+1) p t i)) t :=
  move k B t (post_idx q p t i)

theorem omegaD_shiftOne31 (B : BoundedCoh R) (t : ℕ) (i : ℤ)
    (x : stage k (B.term (i+1)) t) :
    omegaD k (shiftOne31 B) t i x = -(omegaD k B t (i+1) x) := by
  change GenericRaw.eps k t •
    (atStage k (M:=B.term (i+1)) (N:=B.term (i+1+1)) t (-B.cochain.d (i+1)) x) =
      -(GenericRaw.eps k t •
        (atStage k (M:=B.term (i+1)) (N:=B.term (i+1+1)) t (B.cochain.d (i+1)) x))
  rw [map_neg, LinearMap.neg_apply, smul_neg]

theorem move_shiftOne31 (B : BoundedCoh R) (t : ℕ) {i j : ℤ} (h : i=j)
    (x : stage k (B.term (i+1)) t) :
    move k (shiftOne31 B) t h x = move k B t (congrArg (fun z : ℤ => z+1) h) x := by
  cases h
  simp only [move_refl, LinearMap.id_apply]

theorem postD_targetShift31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k ((shiftOne31 B).term (idx q p t i)) t) :
    postD k B (q+1) p t i (targetShiftTerm31 k B q p t i x) =
      -(targetShiftTerm31 k B (q+1) p t i (postD k (shiftOne31 B) q p t i x)) := by
  change move k B t (post_idx (q+1) p t i)
      (omegaD k B t (idx (q+1) p t i) (move k B t (post_idx q p t i) x)) =
    -(move k B t (post_idx (q+1) p t i)
      (move k (shiftOne31 B) t (post_idx q p t i) (omegaD k (shiftOne31 B) t (idx q p t i) x)))
  simp only [omegaD_move, move_shiftOne31, omegaD_shiftOne31, map_neg, neg_neg, move_comp]

theorem preCast_targetShift31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k ((shiftOne31 B).term (idx q p t (i+1))) t) :
    preCast k B (q+1) p t i (targetShiftTerm31 k B q p t (i+1) x) =
      targetShiftTerm31 k B (q+1) p t i (preCast k (shiftOne31 B) q p t i x) := by
  change move k B t (pre_idx (q+1) p t i) (move k B t (post_idx q p t (i+1)) x) =
    move k B t (post_idx (q+1) p t i) (move k (shiftOne31 B) t (pre_idx q p t i) x)
  simp only [move_shiftOne31, move_comp]

theorem exteriorCast_targetShift31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k ((shiftOne31 B).term (idx q p t i)) t) :
    exteriorCast k B (q+1) p t i (targetShiftTerm31 k B q p t i x) =
      targetShiftTerm31 k B (q+1) (p+1) t i (exteriorCast k (shiftOne31 B) q p t i x) := by
  change move k B t (exterior_index (q+1) p t i) (move k B t (post_idx q p t i) x) =
    move k B t (post_idx (q+1) (p+1) t i) (move k (shiftOne31 B) t (exterior_index q p t i) x)
  simp only [move_shiftOne31, move_comp]

theorem stageCast_targetShift31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k ((shiftOne31 B).term (idx q p t i)) (t+1)) :
    stageCast k B (q+1) p t i (targetShiftTerm31 k B q p (t+1) i x) =
      targetShiftTerm31 k B q (p+1) (t+1) i (stageCast k (shiftOne31 B) q p t i x) := by
  change move k B (t+1) (transition_index (q+1) p t i) (move k B (t+1) (post_idx q p (t+1) i) x) =
    move k B (t+1) (post_idx q (p+1) (t+1) i)
      (move k (shiftOne31 B) (t+1) (transition_index q p t i) x)
  simp only [move_shiftOne31, move_comp]

#print axioms omegaD_shiftOne31
#print axioms move_shiftOne31
#print axioms postD_targetShift31
#print axioms preCast_targetShift31
#print axioms exteriorCast_targetShift31
#print axioms stageCast_targetShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end

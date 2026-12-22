import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftCore31

/-! Source degree +1 reindexing for B[1]. A source slot i becomes the
literal old slot i+1; the target degree is reindexed by pre_idx on the
same Ω carrier. This file verifies the original target cast squares,
not a substitution of the global row system by a different DG model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open BoundedCoh (shiftOne31)
open BoundedSingularStage (idx stageCast transition_index)
open BoundedSingularInternal (move move_comp omegaD_move post_idx pre_idx postD preCast)
open BoundedSingularExterior (exteriorCast exterior_index)
open BoundedOmegaDifferential (omegaD)
open BoundedSourceTensor (sourceD)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem sourceD_shiftOne31 (B : BoundedCoh R) (p : ℕ) (i : ℤ) :
    sourceD k (shiftOne31 B) p i = -(sourceD k B p (i+1)) := by
  change atStage k (M:=B.term (i+1)) (N:=B.term (i+1+1)) p (-B.cochain.d (i+1)) =
    -(atStage k (M:=B.term (i+1)) (N:=B.term (i+1+1)) p (B.cochain.d (i+1)))
  rw [map_neg]

theorem postD_sourceShift31 (C : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (C.term (idx q p t (i+1))) t) :
    postD k C (q+1) p t i (preCast k C q p t i x) =
      preCast k C (q+1) p t i (postD k C q p t (i+1) x) := by
  change move k C t (post_idx (q+1) p t i)
      (omegaD k C t (idx (q+1) p t i) (move k C t (pre_idx q p t i) x)) =
    move k C t (pre_idx (q+1) p t i)
      (move k C t (post_idx q p t (i+1)) (omegaD k C t (idx q p t (i+1)) x))
  simp only [omegaD_move, move_comp]

theorem exteriorCast_sourceShift31 (C : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (C.term (idx q p t (i+1))) t) :
    exteriorCast k C (q+1) p t i (preCast k C q p t i x) =
      preCast k C (q+1) (p+1) t i (exteriorCast k C q p t (i+1) x) := by
  change move k C t (exterior_index (q+1) p t i) (move k C t (pre_idx q p t i) x) =
    move k C t (pre_idx (q+1) (p+1) t i) (move k C t (exterior_index q p t (i+1)) x)
  simp only [move_comp]

theorem stageCast_sourceShift31 (C : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (C.term (idx q p t (i+1))) (t+1)) :
    stageCast k C (q+1) p t i (move k C (t+1) (pre_idx q p t i) x) =
      preCast k C q (p+1) (t+1) i (stageCast k C q p t (i+1) x) := by
  change move k C (t+1) (transition_index (q+1) p t i) (move k C (t+1) (pre_idx q p t i) x) =
    move k C (t+1) (pre_idx q (p+1) (t+1) i) (move k C (t+1) (transition_index q p t (i+1)) x)
  simp only [move_comp]

#print axioms sourceD_shiftOne31
#print axioms postD_sourceShift31
#print axioms exteriorCast_sourceShift31
#print axioms stageCast_sourceShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end

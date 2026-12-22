import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupCut31

/-! Exact transports on the actual finite-stage internal differential
and one genuine cup cut. Cochain index casts are discharged using
the already verified native `move`, not erasing the endpoint shift.
These are independent of the signed single-cut cancellation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_refl move_comp omegaD_move postD preCast
  post_idx pre_idx internalStage internalStage_apply)
open BoundedOmegaDifferential (omegaD)
open BoundedSourceTensor (sourceD)
open BoundedInternal (internalSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem omegaMove_cancel_apply31 (B : BoundedCoh R) (t : ℕ) {i j : ℤ}
    (e : i = j) (x : stage k (B.term i) t) :
    move k B t e.symm (move k B t e x) = x := by
  cases e
  simp only [move_refl,LinearMap.id_apply]

theorem internalStage_uncast_apply31 (q : ℤ) (p t : ℕ)
    (a : Carrier k A B t q) (i : ℤ) (x : stage k (A.term i) p) :
    move k B t (post_idx q p t i).symm (internalStage k q t a p i x) =
      omegaD k B t (idx q p t i) (a p i x) -
        internalSign k q p •
          move k B t ((pre_idx q p t i).trans (post_idx q p t i).symm)
            (a p (i+1) (sourceD k A p i x)) := by
  rw [internalStage_apply,map_sub,map_smul,postD,LinearMap.comp_apply,
    omegaMove_cancel_apply31,preCast,move_comp]

theorem boundedCupCut_uncast_apply31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (cupIdx31 r s p m t uₒ i).symm
      (boundedCupCut31 k r s t uₒ p m a b i x) =
      cupRow31 k r s (a p i) (b m (idx r p t i)) x := by
  change move k C (t+uₒ) (cupIdx31 r s p m t uₒ i).symm
    (move k C (t+uₒ) (cupIdx31 r s p m t uₒ i)
      (cupRow31 k r s (a p i) (b m (idx r p t i)) x)) = _
  exact omegaMove_cancel_apply31 k C (t+uₒ) (cupIdx31 r s p m t uₒ i) _

theorem boundedCupCut_omegaD_uncast_apply31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (congrArg (fun j : ℤ => j+1) (cupIdx31 r s p m t uₒ i)).symm
      (omegaD k C (t+uₒ) (idx (r+s) (p+m) (t+uₒ) i)
        (boundedCupCut31 k r s t uₒ p m a b i x)) =
    omegaD k C (t+uₒ) (idx s m uₒ (idx r p t i))
      (cupRow31 k r s (a p i) (b m (idx r p t i)) x) := by
  calc
    _ = omegaD k C (t+uₒ) (idx s m uₒ (idx r p t i))
        (move k C (t+uₒ) (cupIdx31 r s p m t uₒ i).symm
          (boundedCupCut31 k r s t uₒ p m a b i x)) :=
      (omegaD_move k C (t+uₒ) (cupIdx31 r s p m t uₒ i).symm _).symm
    _ = _ := by rw [boundedCupCut_uncast_apply31]

#print axioms omegaMove_cancel_apply31
#print axioms internalStage_uncast_apply31
#print axioms boundedCupCut_uncast_apply31
#print axioms boundedCupCut_omegaD_uncast_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

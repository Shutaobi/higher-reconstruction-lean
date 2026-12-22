import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalNormalize31
import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31

/-! The two genuine terms of the bounded internal differential on
an original cut, prior to summing the arity cuts. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp postD preCast)
open BoundedOmegaDifferential (omegaD)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_internal_post31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (cupInternalOut31 r s p m t uₒ i).symm
      (postD k C (r+s) (p+m) (t+uₒ) i (boundedCupCut31 k r s t uₒ p m a b i x)) =
    omegaD k C (t+uₒ) (idx s m uₒ (idx r p t i))
      (cupRow31 k r s (a p i) (b m (idx r p t i)) x) := by
  rw [postD,LinearMap.comp_apply,move_comp]
  exact boundedCupCut_omegaD_uncast_apply31 k r s p m t uₒ a b i x

theorem boundedCupCut_internal_pre31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term (i+1)) (p+m)) :
    move k C (t+uₒ) (cupInternalOut31 r s p m t uₒ i).symm
      (preCast k C (r+s) (p+m) (t+uₒ) i (boundedCupCut31 k r s t uₒ p m a b (i+1) x)) =
    cupRow31 k r s (cupMovedNext31 k r p t a i) (cupMovedNext31 k s m uₒ b (idx r p t i)) x := by
  let j := idx r p t i
  let e := idxNext31 r p t i
  let e' := idxNext31 s m uₒ j
  let a' := a p (i+1)
  let aMoved := cupMovedNext31 k r p t a i
  have hm : cupRow31 k r s aMoved (b m (j+1)) x =
      move k C (t+uₒ) (congrArg (idx s m uₒ) e)
        (cupRow31 k r s a' (b m (idx r p t (i+1))) x) :=
    LinearMap.congr_fun (cupRow_middleRel31 k B C (idx s m uₒ) e r s a' (b m)) x
  have ht : cupRow31 k r s aMoved (cupMovedNext31 k s m uₒ b j) x =
      move k C (t+uₒ) e' (cupRow31 k r s aMoved (b m (j+1)) x) :=
    LinearMap.congr_fun (cupRow_targetRel31 k C e' r s aMoved (b m (j+1))) x
  calc
    _ = move k C (t+uₒ) e'
        (move k C (t+uₒ) (congrArg (idx s m uₒ) e)
          (cupRow31 k r s a' (b m (idx r p t (i+1))) x)) := by
      change move k C (t+uₒ) (cupInternalOut31 r s p m t uₒ i).symm
        (move k C (t+uₒ) (BoundedSingularInternal.pre_idx (r+s) (p+m) (t+uₒ) i)
          (move k C (t+uₒ) (cupIdx31 r s p m t uₒ (i+1))
            (cupRow31 k r s a' (b m (idx r p t (i+1))) x))) = _
      simp only [move_comp]
      exact (move_comp k C (t+uₒ) (congrArg (idx s m uₒ) e) e'
        (cupRow31 k r s a' (b m (idx r p t (i+1))) x)).symm
    _ = _ := (congrArg (move k C (t+uₒ) e') hm.symm).trans ht.symm

#print axioms boundedCupCut_internal_post31
#print axioms boundedCupCut_internal_pre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

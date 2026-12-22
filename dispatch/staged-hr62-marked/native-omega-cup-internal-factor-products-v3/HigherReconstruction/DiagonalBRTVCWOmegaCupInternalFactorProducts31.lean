import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalNormalize31
import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31

/-! The two actual bounded cups with an internal differential in one
factor are the right and left terms of the normalized signed cut.
Both are compared in their genuine shared original complex term. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp post_idx internalStage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_internal_right31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (cupInternalRightOut31 r s p m t uₒ i)
      (boundedCupCut31 k r (s+1) t uₒ p m a (internalStage k s uₒ b) i x) =
    cupRow31 k r (s+1) (a p i)
      (cupRowInternal31 k s (B.cochain.d (idx r p t i))
        (C.cochain.d (idx s m uₒ (idx r p t i))) (b m (idx r p t i))
        (cupMovedNext31 k s m uₒ b (idx r p t i))) x := by
  let j := idx r p t i
  let e := (post_idx s m uₒ j).symm
  let b' := internalStage k s uₒ b m j
  have h : cupRow31 k r (s+1) (a p i) ((move k C uₒ e).comp b') x =
      move k C (t+uₒ) e (cupRow31 k r (s+1) (a p i) b' x) :=
    LinearMap.congr_fun (cupRow_targetRel31 k C e r (s+1) (a p i) b') x
  calc
    _ = move k C (t+uₒ) e (cupRow31 k r (s+1) (a p i) b' x) := by
      change move k C (t+uₒ) (cupInternalRightOut31 r s p m t uₒ i)
        (move k C (t+uₒ) (cupIdx31 r (s+1) p m t uₒ i)
          (cupRow31 k r (s+1) (a p i) b' x)) = _
      rw [move_comp]
    _ = cupRow31 k r (s+1) (a p i) ((move k C uₒ e).comp b') x := h.symm
    _ = _ := congrArg (fun w => cupRow31 k r (s+1) (a p i) w x)
       (cupRowInternal_actual31 k s m uₒ b j)

theorem boundedCupCut_internal_left31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (cupInternalLeftOut31 r s p m t uₒ i)
      (boundedCupCut31 k (r+1) s t uₒ p m (internalStage k r t a) b i x) =
    cupRow31 k (r+1) s
      (cupRowInternal31 k r (A.cochain.d i) (B.cochain.d (idx r p t i)) (a p i)
        (cupMovedNext31 k r p t a i)) (cupMovedNext31 k s m uₒ b (idx r p t i)) x := by
  let j := idx r p t i
  let e := (post_idx r p t i).symm
  let e' := idxNext31 s m uₒ j
  let a' := internalStage k r t a p i
  let aMoved := (move k B t e).comp a'
  have hm : cupRow31 k (r+1) s aMoved (b m (j+1)) x =
      move k C (t+uₒ) (congrArg (idx s m uₒ) e)
        (cupRow31 k (r+1) s a' (b m (idx (r+1) p t i)) x) :=
    LinearMap.congr_fun (cupRow_middleRel31 k B C (idx s m uₒ) e (r+1) s a' (b m)) x
  have ht : cupRow31 k (r+1) s aMoved (cupMovedNext31 k s m uₒ b j) x =
      move k C (t+uₒ) e' (cupRow31 k (r+1) s aMoved (b m (j+1)) x) :=
    LinearMap.congr_fun (cupRow_targetRel31 k C e' (r+1) s aMoved (b m (j+1))) x
  calc
    _ = move k C (t+uₒ) e'
        (move k C (t+uₒ) (congrArg (idx s m uₒ) e)
          (cupRow31 k (r+1) s a' (b m (idx (r+1) p t i)) x)) := by
      change move k C (t+uₒ) (cupInternalLeftOut31 r s p m t uₒ i)
        (move k C (t+uₒ) (cupIdx31 (r+1) s p m t uₒ i)
          (cupRow31 k (r+1) s a' (b m (idx (r+1) p t i)) x)) = _
      simp only [move_comp]
      exact (move_comp k C (t+uₒ) (congrArg (idx s m uₒ) e) e'
        (cupRow31 k (r+1) s a' (b m (idx (r+1) p t i)) x)).symm
    _ = cupRow31 k (r+1) s aMoved (cupMovedNext31 k s m uₒ b j) x :=
      (congrArg (move k C (t+uₒ) e') hm.symm).trans ht.symm
    _ = _ := congrArg (fun w => cupRow31 k (r+1) s w (cupMovedNext31 k s m uₒ b j) x)
      (cupRowInternal_actual31 k r p t a i)

#print axioms boundedCupCut_internal_right31
#print axioms boundedCupCut_internal_left31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

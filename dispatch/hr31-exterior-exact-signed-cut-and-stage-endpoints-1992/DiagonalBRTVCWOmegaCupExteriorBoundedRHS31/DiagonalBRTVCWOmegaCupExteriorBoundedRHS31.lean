import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorBoundedLHS31
import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31

/-! Both right cup-factor terms of the exterior rule transported
through their actual native exterior_cast and cup output cast.
The middle cochain index uses the same original object. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericTensorDescend (coface)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp)
open BoundedSingularExterior (exteriorStage exterior_index)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_exterior_right_uncast31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) (p+(m+1))) :
    move k C (t+uₒ) (cupExteriorRightOut31 r s p m t uₒ i)
      (boundedCupCut31 k r (s+1) t uₒ p (m+1) a (exteriorStage k s uₒ b) i x) =
    cupRow31 k r (s+1) (a p i)
      (exteriorSign k s • coface k R (B.term (idx r p t i)) m uₒ (b m (idx r p t i))) x := by
  let j := idx r p t i
  let e := exterior_index s m uₒ j
  let ee := cupIdx31 r (s+1) p (m+1) t uₒ i
  let G := coface k R (B.term j) m uₒ (b m j)
  let a₀ := a p i
  have hf : exteriorStage k s uₒ b (m+1) j = exteriorSign k s • (move k C uₒ e).comp G := rfl
  have h0 : cupRow31 k r (s+1) a₀ ((move k C uₒ e).comp G) x =
      move k C (t+uₒ) e (cupRow31 k r (s+1) a₀ G x) :=
    LinearMap.congr_fun (cupRow_targetRel31 k C e r (s+1) a₀ G) x
  have hh : cupRow31 k r (s+1) a₀ (exteriorStage k s uₒ b (m+1) j) x =
      move k C (t+uₒ) e (cupRow31 k r (s+1) a₀ (exteriorSign k s • G) x) := by
    simp only [hf,cupRow_smul_right31,LinearMap.smul_apply,map_smul,h0]
  change move k C (t+uₒ) (cupExteriorRightOut31 r s p m t uₒ i)
    (move k C (t+uₒ) ee (cupRow31 k r (s+1) a₀ (exteriorStage k s uₒ b (m+1) j) x)) = _
  rw [hh]
  rw [move_comp k C (t+uₒ) e ee]
  exact omegaMove_cancel_apply31 k C (t+uₒ) (e.trans ee) _

theorem boundedCupCut_exterior_left_uncast31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) ((p+1)+m)) :
    move k C (t+uₒ) (cupExteriorLeftOut31 r s p m t uₒ i)
      (boundedCupCut31 k (r+1) s t uₒ (p+1) m (exteriorStage k r t a) b i x) =
    cupRow31 k (r+1) s
      (exteriorSign k r • coface k R (A.term i) p t (a p i)) (b m (idx r p t i)) x := by
  let j := idx r p t i
  let j' := idx (r+1) (p+1) t i
  let e := exterior_index r p t i
  let ee := cupIdx31 (r+1) s (p+1) m t uₒ i
  let F := coface k R (A.term i) p t (a p i)
  have hf : exteriorStage k r t a (p+1) i = exteriorSign k r • (move k B t e).comp F := rfl
  have h0 : cupRow31 k (r+1) s ((move k B t e).comp F) (b m j') x =
      move k C (t+uₒ) (congrArg (idx s m uₒ) e) (cupRow31 k (r+1) s F (b m j) x) :=
    LinearMap.congr_fun (cupRow_middleRel31 k B C (idx s m uₒ) e (r+1) s F (b m)) x
  have hh : cupRow31 k (r+1) s (exteriorStage k r t a (p+1) i) (b m j') x =
      move k C (t+uₒ) (congrArg (idx s m uₒ) e)
        (cupRow31 k (r+1) s (exteriorSign k r • F) (b m j) x) := by
    simp only [hf,cupRow_smul_left31,LinearMap.smul_apply,map_smul,h0]
  change move k C (t+uₒ) (cupExteriorLeftOut31 r s p m t uₒ i)
    (move k C (t+uₒ) ee (cupRow31 k (r+1) s (exteriorStage k r t a (p+1) i) (b m j') x)) = _
  rw [hh]
  rw [move_comp k C (t+uₒ) (congrArg (idx s m uₒ) e) ee]
  exact omegaMove_cancel_apply31 k C (t+uₒ) ((congrArg (idx s m uₒ) e).trans ee) _

#print axioms boundedCupCut_exterior_right_uncast31
#print axioms boundedCupCut_exterior_left_uncast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalRebase31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior

/-! The left exterior term of one genuine native cut, using the
original output cochain index and actual exterior differential. Its
coface is moved along the existing native cast, not a replacement
comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open GenericTensorDescend (coface)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp)
open BoundedSingularExterior (exteriorCast exterior_index)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupExteriorOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx s m uₒ (idx r p t i) = idx ((r+s)+1) ((p+m)+1) (t+uₒ) i :=
  (cupIdx31 r s p m t uₒ i).trans (exterior_index (r+s) (p+m) (t+uₒ) i)

theorem cupExteriorRightOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx (r+(s+1)) (p+(m+1)) (t+uₒ) i = idx s m uₒ (idx r p t i) :=
  (cupIdx31 r (s+1) p (m+1) t uₒ i).symm.trans (exterior_index s m uₒ (idx r p t i)).symm

theorem cupExteriorLeftOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx ((r+1)+s) ((p+1)+m) (t+uₒ) i = idx s m uₒ (idx r p t i) :=
  (cupIdx31 (r+1) s (p+1) m t uₒ i).symm.trans
    (congrArg (idx s m uₒ) (exterior_index r p t i).symm)

def boundedCupCutExterior31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    RowAt k (A.term i) (C.term (idx ((r+s)+1) ((p+m)+1) (t+uₒ) i)) ((p+m)+1) (t+uₒ) :=
  exteriorSign k (r+s) • (exteriorCast k C (r+s) (p+m) (t+uₒ) i).comp
    (coface k R (A.term i) (p+m) (t+uₒ) (boundedCupCut31 k r s t uₒ p m a b i))

theorem boundedCupCutExterior_uncast31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) ((p+m)+1)) :
    move k C (t+uₒ) (cupExteriorOut31 r s p m t uₒ i).symm
      (boundedCupCutExterior31 k r s p m t uₒ a b i x) =
    (exteriorSign k (r+s) • coface k R (A.term i) (p+m) (t+uₒ)
      (cupRow31 k r s (a p i) (b m (idx r p t i)))) x := by
  let e := cupIdx31 r s p m t uₒ i
  let ee := exterior_index (r+s) (p+m) (t+uₒ) i
  let F := cupRow31 k r s (a p i) (b m (idx r p t i))
  let c : (C.term (idx s m uₒ (idx r p t i))).M →ₗ[R] (C.term (idx (r+s) (p+m) (t+uₒ) i)).M :=
    BoundedCoh.castComponent C e
  have hco := LinearMap.congr_fun (OmegaCofaceNaturality.coface_post_stage k
    (M:=A.term i) (N:=C.term (idx s m uₒ (idx r p t i))) (T:=C.term (idx (r+s) (p+m) (t+uₒ) i))
    (p+m) (t+uₒ) c F) x
  have hm :
      move k C (t+uₒ) ee
          (move k C (t+uₒ) e (coface k R (A.term i) (p+m) (t+uₒ) F x)) =
        move k C (t+uₒ) (cupExteriorOut31 r s p m t uₒ i)
          (coface k R (A.term i) (p+m) (t+uₒ) F x) :=
    move_comp k C (t+uₒ) e ee _
  change move k C (t+uₒ) (cupExteriorOut31 r s p m t uₒ i).symm
    (exteriorSign k (r+s) • move k C (t+uₒ) ee
      (coface k R (A.term i) (p+m) (t+uₒ) ((atStage k (M:=C.term (idx s m uₒ (idx r p t i)))
        (N:=C.term (idx (r+s) (p+m) (t+uₒ) i)) (t+uₒ) c).comp F) x)) =
      exteriorSign k (r+s) • coface k R (A.term i) (p+m) (t+uₒ) F x
  rw [map_smul,hco]
  change exteriorSign k (r+s) • move k C (t+uₒ) (cupExteriorOut31 r s p m t uₒ i).symm
    (move k C (t+uₒ) ee (move k C (t+uₒ) e (coface k R (A.term i) (p+m) (t+uₒ) F x))) = _
  rw [hm,omegaMove_cancel_apply31]

#print axioms boundedCupCutExterior31
#print axioms boundedCupCutExterior_uncast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31
import HigherReconstruction.DiagonalBRTVCWOmegaCupSignedRawTransitions31

/-! The right-operand Ω transition for a genuine bounded cup cut,
including the original cochain term transports. The pure first
letter spans the correct normalized tensor level; extension to the
entire finite arity sum also needs the missing zero-arity cut. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert prepend)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx transitionStage transition_index stageCast)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_trans_second_read31 (r s : ℤ) (t uₒ p m : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (c : R)
    (x : stage k (A.term i) (p+m)) :
    boundedCupCut31 k r s t (uₒ+1) p (m+1) a (transitionStage k s uₒ b) i
        (insert k (A.term i) (p+m) c x) =
      exteriorSign k (r+s) • stageCast k C (r+s) (p+m) (t+uₒ) i
        (insert k (C.term (idx (r+s) (p+m) (t+uₒ) i)) (t+uₒ) c
          (boundedCupCut31 k r s t uₒ p m a b i x)) := by
  let j := idx r p t i
  let f := a p i
  let g := b m j
  let e₀ := cupIdx31 r s p m t uₒ i
  let e₁ := cupIdx31 r s p (m+1) t (uₒ+1) i
  let eT := transition_index s m uₒ j
  let eE := transition_index (r+s) (p+m) (t+uₒ) i
  let y := cupRow31 k r s f g x
  let w := insert k (A.term i) (p+m) c x
  have hg : transitionStage k (A:=B) (B:=C) s uₒ b (m+1) j =
      (omegaObjCast31 k C (uₒ+1) eT).comp
        (exteriorSign k s • prepend k m uₒ g) :=
    (LinearMap.comp_smul _ _ _).symm
  have hforward : cupRow31 k r s f (transitionStage k (A:=B) (B:=C) s uₒ b (m+1) j) w =
      omegaObjCast31 k C ((t+uₒ)+1) eT
        (exteriorSign k (r+s) • insert k (C.term (idx s m uₒ j)) (t+uₒ) c y) := by
    rw [hg,cupRow_targetRel31]
    change (omegaObjCast31 k C ((t+uₒ)+1) eT)
      (cupRow31 k r s f (exteriorSign k s • prepend k m uₒ g) w) = _
    rw [cupRow_trans_second_read31 k r s f g c x]
  have hpath : omegaObjCast31 k C ((t+uₒ)+1) e₁
      (omegaObjCast31 k C ((t+uₒ)+1) eT (insert k (C.term (idx s m uₒ j)) (t+uₒ) c y)) =
      omegaObjCast31 k C ((t+uₒ)+1) eE
        (insert k (C.term (idx (r+s) (p+m) (t+uₒ) i)) (t+uₒ) c (omegaObjCast31 k C (t+uₒ) e₀ y)) := by
    rw [← omegaObjCast_insert31 k C e₀ (t+uₒ) c y,
      omegaObjCast_comp_apply31 k C _ eT e₁,omegaObjCast_comp_apply31 k C _ e₀ eE]
    have he : eT.trans e₁ = e₀.trans eE := Subsingleton.elim _ _
    exact congrArg (fun e : idx s m uₒ j = idx (r+s) ((p+m)+1) ((t+uₒ)+1) i =>
      omegaObjCast31 k C ((t+uₒ)+1) e (insert k (C.term (idx s m uₒ j)) (t+uₒ) c y)) he
  change omegaObjCast31 k C ((t+uₒ)+1) e₁
      (cupRow31 k r s f (transitionStage k (A:=B) (B:=C) s uₒ b (m+1) j) w) = _
  rw [hforward]
  simp only [map_smul]
  exact congrArg (fun z => exteriorSign k (r+s) • z) hpath

#print axioms boundedCupCut_trans_second_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

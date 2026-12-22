import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31
import HigherReconstruction.DiagonalBRTVCWOmegaCupSignedRawTransitions31

/-! The left-operand Ω transition for the original bounded cut.
The middle complex degree moves by the literal transition_index.
The final change is both the original complex-term transport and
the finite arity rebase; no lift of an unrelated representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert prepend)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx transitionStage transition_index stageCast)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupLeftTransitionIndex31 (r s : ℤ) (t uₒ p m : ℕ) (i : ℤ) :
    idx (r+s) ((p+1)+m) ((t+1)+uₒ) i =
      idx (r+s) ((p+m)+1) ((t+uₒ)+1) i :=
  congrArg₂ (fun a b : ℕ => idx (r+s) a b i) (prefixAritySwap31 p m) (prefixAritySwap31 t uₒ)

def cupLeftOutRel31 (C : BoundedCoh R) (r s : ℤ) (t uₒ p m : ℕ) (i : ℤ) :
    RowAt k (C.term (idx (r+s) ((p+1)+m) ((t+1)+uₒ) i))
      (C.term (idx (r+s) ((p+m)+1) ((t+uₒ)+1) i)) ((t+1)+uₒ) ((t+uₒ)+1) :=
  (arityCast31 k _ (prefixAritySwap31 t uₒ)).comp
    (omegaObjCast31 k C ((t+1)+uₒ) (cupLeftTransitionIndex31 r s t uₒ p m i))

theorem boundedCupCut_trans_first_read31 (r s : ℤ) (t uₒ p m : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (c : R)
    (x : stage k (A.term i) (p+m)) :
    cupLeftOutRel31 k C r s t uₒ p m i
      (boundedCupCut31 k r s (t+1) uₒ (p+1) m (transitionStage k r t a) b i
        (arityCast31 k (A.term i) (prefixAritySwap31 p m).symm
          (insert k (A.term i) (p+m) c x))) =
      exteriorSign k (r+s) • stageCast k C (r+s) (p+m) (t+uₒ) i
        (insert k (C.term (idx (r+s) (p+m) (t+uₒ) i)) (t+uₒ) c
          (boundedCupCut31 k r s t uₒ p m a b i x)) := by
  let j₀ := idx r p t i
  let j₁ := idx r (p+1) (t+1) i
  let d₀ := idx s m uₒ j₀
  let f := a p i
  let g := b m j₀
  let f' := exteriorSign k r • prepend k p t f
  let x' := arityCast31 k (A.term i) (prefixAritySwap31 p m).symm (insert k (A.term i) (p+m) c x)
  let y := cupRow31 k r s f g x
  let z := cupRow31 k r s f' g x'
  let eT := transition_index r p t i
  let eM := congrArg (idx s m uₒ) eT
  let e₀ := cupIdx31 r s p m t uₒ i
  let e₁ := cupIdx31 r s (p+1) m (t+1) uₒ i
  let eL := cupLeftTransitionIndex31 r s t uₒ p m i
  let eE := transition_index (r+s) (p+m) (t+uₒ) i
  have hf : transitionStage k (A:=A) (B:=B) r t a (p+1) i =
      (omegaObjCast31 k B (t+1) eT).comp f' :=
    (LinearMap.comp_smul _ _ _).symm
  have hforward : cupRow31 k r s (transitionStage k (A:=A) (B:=B) r t a (p+1) i) (b m j₁) x' =
      omegaObjCast31 k C ((t+1)+uₒ) eM z := by
    rw [hf]
    exact congrArg (fun u => u x')
      (cupRow_middleRel31 k B C (idx s m uₒ) eT r s f' (fun j => b m j))
  have hpath : cupLeftOutRel31 k C r s t uₒ p m i
      (omegaObjCast31 k C ((t+1)+uₒ) e₁ (omegaObjCast31 k C ((t+1)+uₒ) eM z)) =
      omegaObjCast31 k C ((t+uₒ)+1) (e₀.trans eE)
        (arityCast31 k (C.term d₀) (prefixAritySwap31 t uₒ) z) := by
    change arityCast31 k _ (prefixAritySwap31 t uₒ)
      (omegaObjCast31 k C ((t+1)+uₒ) eL
        (omegaObjCast31 k C ((t+1)+uₒ) e₁ (omegaObjCast31 k C ((t+1)+uₒ) eM z))) = _
    rw [omegaObjCast_comp_apply31 k C _ eM e₁,
      omegaObjCast_comp_apply31 k C _ (eM.trans e₁) eL,omegaObjCast_arityCast31]
  have hr : arityCast31 k (C.term d₀) (prefixAritySwap31 t uₒ) z =
      exteriorSign k (r+s) • insert k (C.term d₀) (t+uₒ) c y :=
    cupRow_trans_first_read31 k r s f g c x
  have hfinish : omegaObjCast31 k C ((t+uₒ)+1) (e₀.trans eE)
      (exteriorSign k (r+s) • insert k (C.term d₀) (t+uₒ) c y) =
      exteriorSign k (r+s) • omegaObjCast31 k C ((t+uₒ)+1) eE
        (insert k (C.term (idx (r+s) (p+m) (t+uₒ) i)) (t+uₒ) c (omegaObjCast31 k C (t+uₒ) e₀ y)) := by
    rw [map_smul,← omegaObjCast_insert31 k C e₀ (t+uₒ) c y,
      omegaObjCast_comp_apply31 k C _ e₀ eE]
  change cupLeftOutRel31 k C r s t uₒ p m i
    (omegaObjCast31 k C ((t+1)+uₒ) e₁
      (cupRow31 k r s (transitionStage k (A:=A) (B:=B) r t a (p+1) i) (b m j₁) x')) = _
  rw [hforward,hpath,hr]
  exact hfinish

#print axioms cupLeftTransitionIndex31
#print axioms boundedCupCut_trans_first_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFactorProducts31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalAdjacentCuts31

/-! The actual bounded internal Leibniz equation at one arity cut,
in the original output component, prior to the finite convolution.
The RHS cochain degree paths are arithmetic equalities in the same
bounded complex, not comparison isomorphisms. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp internalStage postD preCast)
open BoundedSourceTensor (sourceD)
open BoundedInternal (internalSign)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupInternalRightDegree31 (r s : ℤ) : r+(s+1) = (r+s)+1 := by omega
theorem cupInternalLeftDegree31 (r s : ℤ) : (r+1)+s = (r+s)+1 := by omega

theorem boundedCupCut_internal_leibniz_normalized31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (x : stage k (A.term i) (p+m)) :
    move k C (t+uₒ) (cupInternalOut31 r s p m t uₒ i).symm
      (postD k C (r+s) (p+m) (t+uₒ) i (boundedCupCut31 k r s t uₒ p m a b i x) -
        internalSign k (r+s) (p+m) • preCast k C (r+s) (p+m) (t+uₒ) i
          (boundedCupCut31 k r s t uₒ p m a b (i+1) (sourceD k A (p+m) i x))) =
    move k C (t+uₒ) (cupInternalRightOut31 r s p m t uₒ i)
      (boundedCupCut31 k r (s+1) t uₒ p m a (internalStage k s uₒ b) i x) +
    exteriorSign k s • move k C (t+uₒ) (cupInternalLeftOut31 r s p m t uₒ i)
      (boundedCupCut31 k (r+1) s t uₒ p m (internalStage k r t a) b i x) := by
  simp only [map_sub,map_smul,boundedCupCut_internal_post31,boundedCupCut_internal_pre31,
    boundedCupCut_internal_right31,boundedCupCut_internal_left31]
  let j := idx r p t i
  let l := idx s m uₒ j
  exact LinearMap.congr_fun
    (cupRow_internal_leibniz31 k r s (A.cochain.d i) (B.cochain.d j) (C.cochain.d l)
      (a p i) (cupMovedNext31 k r p t a i)
      (b m j) (cupMovedNext31 k s m uₒ b j)) x

theorem boundedCupCut_internal_leibniz31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (x : stage k (A.term i) (p+m)) :
    postD k C (r+s) (p+m) (t+uₒ) i (boundedCupCut31 k r s t uₒ p m a b i x) -
        internalSign k (r+s) (p+m) • preCast k C (r+s) (p+m) (t+uₒ) i
          (boundedCupCut31 k r s t uₒ p m a b (i+1) (sourceD k A (p+m) i x)) =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q (p+m) (t+uₒ) i) (cupInternalRightDegree31 r s))
      (boundedCupCut31 k r (s+1) t uₒ p m a (internalStage k s uₒ b) i x) +
    exteriorSign k s •
      move k C (t+uₒ) (congrArg (fun q : ℤ => idx q (p+m) (t+uₒ) i) (cupInternalLeftDegree31 r s))
        (boundedCupCut31 k (r+1) s t uₒ p m (internalStage k r t a) b i x) := by
  let e := cupInternalOut31 r s p m t uₒ i
  have h := congrArg (move k C (t+uₒ) e)
    (boundedCupCut_internal_leibniz_normalized31 k r s p m t uₒ a b i x)
  rw [omegaMove_cancel_apply31 k C (t+uₒ) e.symm, map_add, map_smul, move_comp, move_comp] at h
  exact h

#print axioms boundedCupCut_internal_leibniz_normalized31
#print axioms boundedCupCut_internal_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

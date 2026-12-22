import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorBoundedRHS31
import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorLinearCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalActualCut31

/-! Actual exterior Leibniz at one finite bounded cut. The only
remaining bookkeeping is reindexing the two finite arity sums. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp move_refl)
open BoundedSingularExterior (exteriorStage)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_exterior_leibniz_normalized31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) ((p+m)+1)) :
    move k C (t+uₒ) (cupExteriorOut31 r s p m t uₒ i).symm
      (boundedCupCutExterior31 k r s p m t uₒ a b i x) =
    move k C (t+uₒ) (cupExteriorRightOut31 r s p m t uₒ i)
      (boundedCupCut31 k r (s+1) t uₒ p (m+1) a (exteriorStage k s uₒ b) i x) +
    exteriorSign k s • move k C (t+uₒ) (cupExteriorLeftOut31 r s p m t uₒ i)
      (boundedCupCut31 k (r+1) s t uₒ (p+1) m (exteriorStage k r t a) b i
        (arityCast31 k (A.term i) (prefixAritySwap31 p m).symm x)) := by
  rw [boundedCupCutExterior_uncast31,boundedCupCut_exterior_right_uncast31,boundedCupCut_exterior_left_uncast31]
  exact LinearMap.congr_fun (cupRow_exterior_leibniz_linear31 k r s (a p i) (b m (idx r p t i))) x

theorem boundedCupCut_exterior_leibniz31 (r s : ℤ) (p m t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (x : stage k (A.term i) ((p+m)+1)) :
    boundedCupCutExterior31 k r s p m t uₒ a b i x =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q ((p+m)+1) (t+uₒ) i) (cupInternalRightDegree31 r s))
      (boundedCupCut31 k r (s+1) t uₒ p (m+1) a (exteriorStage k s uₒ b) i x) +
    exteriorSign k s • move k C (t+uₒ)
      (congrArg₂ (fun q n => idx q n (t+uₒ) i) (cupInternalLeftDegree31 r s) (prefixAritySwap31 p m))
      (boundedCupCut31 k (r+1) s t uₒ (p+1) m (exteriorStage k r t a) b i
        (arityCast31 k (A.term i) (prefixAritySwap31 p m).symm x)) := by
  let e := cupExteriorOut31 r s p m t uₒ i
  have h := congrArg (move k C (t+uₒ) e)
    (boundedCupCut_exterior_leibniz_normalized31 k r s p m t uₒ a b i x)
  rw [omegaMove_cancel_apply31 k C (t+uₒ) e.symm,map_add,map_smul,move_comp,move_comp] at h
  exact h

theorem cut_arity_degree_cast_apply31 {q q' : ℤ} {n n' : ℕ} (eq : q = q') (en : n = n')
    (t : ℕ) (i : ℤ) (f : RowAt k (A.term i) (C.term (idx q n t i)) n t)
    (x : stage k (A.term i) n') :
    cast (congrArg₂ (fun d l => RowAt k (A.term i) (C.term (idx d l t i)) l t) eq en) f x =
      move k C t (congrArg₂ (fun d l => idx d l t i) eq en)
        (f (arityCast31 k (A.term i) en.symm x)) := by
  cases eq
  cases en
  calc
    _ = f x := rfl
    _ = _ := by rw [move_refl,arityCast_refl31,LinearMap.id_apply,LinearMap.id_apply]

#print axioms boundedCupCut_exterior_leibniz_normalized31
#print axioms boundedCupCut_exterior_leibniz31
#print axioms cut_arity_degree_cast_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

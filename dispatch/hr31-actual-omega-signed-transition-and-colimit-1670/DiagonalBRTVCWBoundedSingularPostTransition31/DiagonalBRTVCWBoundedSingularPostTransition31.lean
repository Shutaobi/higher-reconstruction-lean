import HigherReconstruction.DiagonalBRTVCWBoundedSingularPostStage31
import HigherReconstruction.DiagonalBRTVCWOmegaPrependNaturality

/-! Actual compatibility of postcomposition with the signed original
Ω transition (9.1). The outer map acts below the new target letter. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage

open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx transition_index transitionStage)
open OmegaCofaceNaturality (prepend_post_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem postStage_transition31 (f : Chain B.cochain C.cochain)
    (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    transitionStage k (A:=A) (B:=C) q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) =
      postStage31 k (A:=A) (B:=B) (C:=C) f q (t+1) (transitionStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero => simp only [transitionStage, postStage31, LinearMap.comp_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [transitionStage, postStage31, postTerm31, prepend_post_stage,
      LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (fun z => BoundedExterior.exteriorSign k q • z)
      ((postTerm_move31 k f (t+1) (transition_index q p t i)
        (GenericRaw.prepend k (M:=A.term i) (N:=B.term (idx q p t i)) p t (a p i) x)).symm)

#print axioms postStage_transition31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage
end

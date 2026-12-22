import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePost31

/-! Actual odd ordinary postcomposition after an ordinary degree-zero
postcomposition, on the same Ω rows and full limit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularHom (Limit j)
open BoundedSingularPostStage (postTerm31 postStage31 postLimit31 post_limit_j31)
open GenericRaw (eps)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem postPlusOne_after_stage31 (f : Chain B.cochain C.cochain)
    (g : Chain C.cochain (shiftOne31 D).cochain) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    shiftTargetLinear31 k A D q t
        (postStage31 k (A:=A) (B:=C) (C:=shiftOne31 D) g q t
          (postStage31 k (A:=A) (B:=B) (C:=C) f q t a)) =
      shiftTargetLinear31 k A D q t
        (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 D) (Chain.comp g f) q t a) := by
  funext p i
  let j0 := idx q p t i
  let u := targetShiftTerm31 k D q p t i
  have ht : postTerm31 k (B:=B) (C:=shiftOne31 D) (Chain.comp g f) t j0 =
      (postTerm31 k (B:=C) (C:=shiftOne31 D) g t j0).comp (postTerm31 k (B:=B) (C:=C) f t j0) :=
    atStage_comp k (M:=B.term j0) (N:=C.term j0) (T:=(shiftOne31 D).term j0) t (f.app j0) (g.app j0)
  change eps k t • u.comp ((postTerm31 k (B:=C) (C:=shiftOne31 D) g t j0).comp
      ((postTerm31 k (B:=B) (C:=C) f t j0).comp (a p i))) =
    eps k t • u.comp ((postTerm31 k (B:=B) (C:=shiftOne31 D) (Chain.comp g f) t j0).comp (a p i))
  rw [ht,LinearMap.comp_assoc]

theorem postPlusOne_after31 (f : Chain B.cochain C.cochain)
    (g : Chain C.cochain (shiftOne31 D).cochain) (q : ℤ) (x : Limit k A B q) :
    postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q
        (postLimit31 k (A:=A) (B:=B) (C:=C) f q x) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp g f) q x := by
  have h : (postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q).comp
      (postLimit31 k (A:=A) (B:=B) (C:=C) f q) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp g f) q := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q
        (postLimit31 k (A:=A) (B:=B) (C:=C) f q (j k A B q t a)) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp g f) q (j k A B q t a)
    rw [post_limit_j31, postOrdinaryPlusOne_j31, postOrdinaryPlusOne_j31]
    exact congrArg (j k A D (q+1) t) (postPlusOne_after_stage31 k f g q t a)
  exact LinearMap.congr_fun h x

#print axioms postPlusOne_after_stage31
#print axioms postPlusOne_after31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end

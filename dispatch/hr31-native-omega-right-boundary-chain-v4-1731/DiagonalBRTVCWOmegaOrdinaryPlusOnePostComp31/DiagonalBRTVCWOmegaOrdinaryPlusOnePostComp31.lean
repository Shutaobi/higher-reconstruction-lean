import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePost31

/-! Left postcomposition by an ordinary degree-zero map preserves the
specific signed degree+1 ordinary postcomposition on the genuine
singular Yoneda carriers and their Ω colimit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31 shiftOneMap31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move post_idx)
open BoundedSingularHom (Limit j)
open BoundedSingularPostStage (postTerm31 postTerm_move31 postStage31 postLimit31 post_limit_j31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem postPlusOne_comp_stage31 (f : Chain B.cochain (shiftOne31 C).cochain)
    (g : Chain C.cochain D.cochain) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    postStage31 k (A:=A) (B:=C) (C:=D) g (q+1) t
        (shiftTargetLinear31 k A C q t (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 C) f q t a)) =
      shiftTargetLinear31 k A D q t (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 D)
        (Chain.comp (shiftOneMap31 g) f) q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  let j0 := idx q p t i
  let e : j0+1 = idx (q+1) p t i := post_idx q p t i
  change postTerm31 k (B:=C) (C:=D) g t (idx (q+1) p t i)
      (GenericRaw.eps k t • move k C t e (postTerm31 k (B:=B) (C:=shiftOne31 C) f t j0 (a p i x))) =
    GenericRaw.eps k t • move k D t e
      (postTerm31 k (B:=B) (C:=shiftOne31 D) (Chain.comp (shiftOneMap31 g) f) t j0 (a p i x))
  rw [map_smul, postTerm_move31 k g t e]
  have h := LinearMap.congr_fun
    (atStage_comp k (M:=B.term j0) (N:=C.term (j0+1)) (T:=D.term (j0+1))
      t (f.app j0) (g.app (j0+1))) (a p i x)
  exact congrArg (fun z : stage k (D.term (j0+1)) t => GenericRaw.eps k t • move k D t e z) h.symm

theorem postPlusOne_comp31 (f : Chain B.cochain (shiftOne31 C).cochain)
    (g : Chain C.cochain D.cochain) (q : ℤ) (x : Limit k A B q) :
    postLimit31 k (A:=A) (B:=C) (C:=D) g (q+1)
        (postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q x) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp (shiftOneMap31 g) f) q x := by
  have he : (postLimit31 k (A:=A) (B:=C) (C:=D) g (q+1)).comp
      (postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp (shiftOneMap31 g) f) q := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change postLimit31 k (A:=A) (B:=C) (C:=D) g (q+1)
        (postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q (j k A B q t a)) =
      postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=D) (Chain.comp (shiftOneMap31 g) f) q (j k A B q t a)
    rw [postOrdinaryPlusOne_j31, post_limit_j31, postOrdinaryPlusOne_j31]
    exact congrArg (j k A D (q+1) t) (postPlusOne_comp_stage31 k f g q t a)
  exact LinearMap.congr_fun he x

#print axioms postPlusOne_comp_stage31
#print axioms postPlusOne_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end

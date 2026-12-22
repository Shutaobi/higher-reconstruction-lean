import HigherReconstruction.DiagonalBRTVCWBoundedSingularPostTransition31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPre
import HigherReconstruction.DiagonalBRTVCWBoundedFirstYPost

/-! Ordinary postcomposition on the same singular Yoneda colimit, its
mark on the original Θ, and its exact interchange with ordinary
precomposition. These are the two sides needed for the selected arrow
test, without invoking arbitrary positive-arity cup composition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage

open DiagonalTower (Chain)
open DiagonalClasses (H cls exacts onH onH_cls)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularHom (cochain Limit rise j differential differential_j thetaCycle)
open BoundedSingularPreStage (pre)
open BoundedSingularPre (preLimit pre_j preFullChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem post_natural31 (f : Chain B.cochain C.cochain) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (postStageLinear31 k (A:=A) (B:=B) (C:=C) f q t).comp (rise k A B q s t h) =
      (rise k A C q s t h).comp (postStageLinear31 k (A:=A) (B:=B) (C:=C) f q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=A) (B:=B) q n)
    (fun n => transitionLinear k (A:=A) (B:=C) q n)
    (postStageLinear31 k (A:=A) (B:=B) (C:=C) f q)
    (fun n => LinearMap.ext fun a => (postStage_transition31 k (A:=A) (B:=B) (C:=C) f q n a).symm)
    s t h

def postLimit31 (f : Chain B.cochain C.cochain) (q : ℤ) : Limit k A B q →ₗ[k] Limit k A C q :=
  Module.DirectLimit.map (postStageLinear31 k (A:=A) (B:=B) (C:=C) f q)
    (post_natural31 k (A:=A) (B:=B) (C:=C) f q)

theorem post_limit_j31 (f : Chain B.cochain C.cochain) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    postLimit31 k (A:=A) (B:=B) (C:=C) f q (j k A B q t a) =
      j k A C q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) :=
  Module.DirectLimit.map_apply_of (postStageLinear31 k (A:=A) (B:=B) (C:=C) f q)
    (post_natural31 k (A:=A) (B:=B) (C:=C) f q) a

private theorem post_limit_d31 (f : Chain B.cochain C.cochain) (q : ℤ) :
    (differential k A C q).comp (postLimit31 k (A:=A) (B:=B) (C:=C) f q) =
      (postLimit31 k (A:=A) (B:=B) (C:=C) f (q+1)).comp (differential k A B q) := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro a
  change differential k A C q (postLimit31 k (A:=A) (B:=B) (C:=C) f q (j k A B q t a)) =
    postLimit31 k (A:=A) (B:=B) (C:=C) f (q+1) (differential k A B q (j k A B q t a))
  rw [post_limit_j31, differential_j, differential_j, post_limit_j31]
  exact congrArg (j k A C (q+1) t) ((postStageChain31 k (A:=A) (B:=B) (C:=C) f t).comm q a)

def postFullChain31 (f : Chain B.cochain C.cochain) :
    Chain (cochain k A B) (cochain k A C) where
  app q := postLimit31 k (A:=A) (B:=B) (C:=C) f q
  comm q a := LinearMap.congr_fun (post_limit_d31 k (A:=A) (B:=B) (C:=C) f q) a

private theorem pre_post_stage31 (f : Chain A.cochain B.cochain) (g : Chain C.cochain D.cochain)
    (q : ℤ) (t : ℕ) (x : Carrier k B C t q) :
    pre k (A:=A) (B:=B) (C:=D) f q t (postStage31 k (A:=B) (B:=C) (C:=D) g q t x) =
      postStage31 k (A:=A) (B:=C) (C:=D) g q t (pre k (A:=A) (B:=B) (C:=C) f q t x) := by
  funext p i
  exact LinearMap.comp_assoc _ _ _

theorem pre_post_limit31 (f : Chain A.cochain B.cochain) (g : Chain C.cochain D.cochain)
    (q : ℤ) :
    (preLimit k (A:=A) (B:=B) (C:=D) f q).comp (postLimit31 k (A:=B) (B:=C) (C:=D) g q) =
      (postLimit31 k (A:=A) (B:=C) (C:=D) g q).comp (preLimit k (A:=A) (B:=B) (C:=C) f q) := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro x
  change preLimit k (A:=A) (B:=B) (C:=D) f q
      (postLimit31 k (A:=B) (B:=C) (C:=D) g q (j k B C q t x)) =
    postLimit31 k (A:=A) (B:=C) (C:=D) g q
      (preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t x))
  rw [post_limit_j31, pre_j, pre_j, post_limit_j31]
  exact congrArg (j k A D q t) (pre_post_stage31 k f g q t x)

theorem pre_post_onH31 (f : Chain A.cochain B.cochain) (g : Chain C.cochain D.cochain)
    (q : ℤ) (x : H (cochain k B C) q) :
    onH (preFullChain k (A:=A) (B:=B) (C:=D) f) q
        (onH (postFullChain31 k (A:=B) (B:=C) (C:=D) g) q x) =
      onH (postFullChain31 k (A:=A) (B:=C) (C:=D) g) q
        (onH (preFullChain k (A:=A) (B:=B) (C:=C) f) q x) := by
  obtain ⟨a,rfl⟩ := (exacts (cochain k B C) q).mkQ_surjective x
  change onH (preFullChain k (A:=A) (B:=B) (C:=D) f) q
      (onH (postFullChain31 k (A:=B) (B:=C) (C:=D) g) q (cls (cochain k B C) q a)) =
    onH (postFullChain31 k (A:=A) (B:=C) (C:=D) g) q
      (onH (preFullChain k (A:=A) (B:=B) (C:=C) f) q (cls (cochain k B C) q a))
  simp only [onH_cls]
  apply congrArg (cls (cochain k A D) q)
  exact Subtype.ext (LinearMap.congr_fun (pre_post_limit31 k f g q) a.val)

theorem post_singular_theta31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    (postFullChain31 k (A:=A) (B:=B) (C:=C) g).app 0 (thetaCycle k (A:=A) (B:=B) f).val =
      (thetaCycle k (A:=A) (B:=C) (Chain.comp g f)).val := by
  change postLimit31 k (A:=A) (B:=B) (C:=C) g 0
      (j k A B 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) f)) =
    j k A C 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=C) (Chain.comp g f))
  rw [post_limit_j31]
  exact congrArg (j k A C 0 0) (BoundedFirstYPost.post_thetaChain k f g)

#print axioms post_limit_j31
#print axioms postFullChain31
#print axioms pre_post_limit31
#print axioms pre_post_onH31
#print axioms post_singular_theta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage
end

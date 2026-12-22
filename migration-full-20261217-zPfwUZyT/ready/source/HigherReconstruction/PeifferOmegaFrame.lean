import HigherReconstruction.PeifferOmegaActions
import HigherReconstruction.PeifferSemiLocal

/-! # Constructing the finite free dual frame from residues -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


namespace Omega

variable {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (O k) R)


def dual : Omega k R ≃ₗ[k] (R →ₗ[O k] O k) :=
  unwrap.trans (finiteEquiv b).symm

theorem undo (f : Omega k R) : finitePair b (dual b f) = unwrap f :=
  (finiteEquiv b).apply_symm_apply _

theorem dual_post (u : R →ₗ[O k] R) (f : Omega k R) :
    dual b (post u f) = (dual b f).comp u := by
  apply (finiteEquiv b).injective
  change finitePair b (dual b (post u f)) = finitePair b ((dual b f).comp u)
  rw [undo,← finitePair_natural b b,undo]
  rfl

theorem dual_left (a : R) (f : Omega k R) (t : R) :
    dual b (left a f) t = dual b f (t*a) :=
  DFunLike.congr_fun (dual_post b (LinearMap.mulRight (O k) a) f) t

theorem dual_right (a : R) (f : Omega k R) (t : R) :
    dual b (right a f) t = dual b f (a*t) :=
  DFunLike.congr_fun (dual_post b (LinearMap.mulLeft (O k) a) f) t

theorem dual_smul (o : O k) (f : Omega k R) :
    dual b (o • f) = o • dual b f := by
  apply LinearMap.ext
  intro t
  change dual b (left (algebraMap (O k) R o) f) t = o • dual b f t
  rw [dual_left,← Algebra.commutes,← Algebra.smul_def,map_smul]

def dualO : Omega k R ≃ₗ[O k] (R →ₗ[O k] O k) where
  toFun := dual b
  invFun := (dual b).symm
  left_inv := (dual b).symm_apply_apply
  right_inv := (dual b).apply_symm_apply
  map_add' := map_add (dual b)
  map_smul' := dual_smul b

theorem dualO_dot (f : Omega k R) (l : L k) (t : R) :
    f.dot l t = residue (k:=k) (dualO b f t • part (k:=k) l) := by
  rw [dot,← undo b,finitePair_pure]
  rfl

variable {A : Type u} [Ring A] [Algebra k A] [Algebra k R] [IsScalarTower k (O k) R]
  (q : A →ₐ[k] R) (onto : Function.Surjective q)
  (g : O k →+* A) (parameter : ∀ o, q (g o) = algebraMap (O k) R o)

def frame : FixedPhi.DualFrame (actions q) (O k) R ι where
  q := q.toRingHom
  onto := onto
  centre := RingEquiv.refl _
  parameter := g
  parameter_action o f := congrArg (fun x => left x f) (parameter o)
  basis := b
  dual := dualO b
  left a f t := dual_left b (q a) f t
  right f a t := dual_right b (q a) f t
  central d f t := dual_left b d.val f t

include b onto parameter in
theorem scalars : FixedPhi.EndScalars (actions q) := (frame b q onto g parameter).endScalars

include b onto parameter in
theorem finite [IsLocalRing (O k)] [IsNoetherianRing (O k)] :
    Finite (MaximalSpectrum (Subring.center R)) :=
  PeifferBar.SemiLocal.dual (O k) (frame b q onto g parameter)

#print axioms dual_post
#print axioms dualO_dot
#print axioms frame
#print axioms scalars
#print axioms finite
end Omega
end HigherReconstruction.ResidueDual


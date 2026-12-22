import HigherReconstruction.HHBCKPullLinear

/-! The change-of-scalars map used on normalized bar cochains is the
same as derived restriction via the marked coefficient isomorphisms.
The base algebra and the grading are arbitrary at this point. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
open CategoryTheory HHBarMap HHBarMap.LiteralK HHArityCone
universe u
variable {k Λ A Q R B I S T : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {j : Arrow D P} {q : R →ₐ[k] A} (h : j.Over q) (U : RightAct k A S)
  (W : RightAct k A T) (p : ℤ) (ff : j.restrictD.FullyFaithful)

def restrictNormal :
    NormalH P U W p ≃ₗ[k] NormalH D (inflate q U) (inflate q W) p :=
  (nativeBarExt P U W p).trans
    ((restrictExt h U W p ff).trans
      (nativeBarExt D (inflate q U) (inflate q W) p).symm)

theorem restrictNormal_square (x : NormalH P U W p) :
    nativeBarExt D (inflate q U) (inflate q W) p (restrictNormal h U W p ff x) =
      restrictExt h U W p ff (nativeBarExt P U W p x) :=
  (nativeBarExt D (inflate q U) (inflate q W) p).apply_symm_apply
    (restrictExt h U W p ff (nativeBarExt P U W p x))

#print axioms restrictNormal
#print axioms restrictNormal_square
end HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
end

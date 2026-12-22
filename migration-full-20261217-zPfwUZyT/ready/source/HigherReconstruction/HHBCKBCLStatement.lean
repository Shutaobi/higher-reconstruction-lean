import HigherReconstruction.HHBCKRestriction
import HigherReconstruction.HHBCLocalization

/-! BCL Prop. 9.2, Thm. 4.26 and Cor. 4.29 in right-module conventions:
the actual restriction functor on the localization is fully faithful.
The hypotheses of the application to the literal h-adjoined algebra
are checked at the DG algebra level, independently of any derived
Hom calculation. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u

def NativeBCL (k : Type u) [Field k] : Prop :=
  ∀ {Λ R A Q B I : Type u} [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
    {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
    (j : Arrow D P) (e : Λ) (t : Q), FreelyKills j e t →
      Nonempty j.restrictD.FullyFaithful

theorem native_on_adjoin {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Nontrivial Λ] (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]
    (bcl : NativeBCL k) : Nonempty (adjoin X).restrictD.FullyFaithful :=
  bcl (adjoin X) X.e X.hc (actual_model X)

#print axioms native_on_adjoin
end HigherReconstruction.PeifferBar.NCCR.BCL
end

import HigherReconstruction.HHBCKRestriction
import HigherReconstruction.HHBCKNative

/-! Full faithfulness of restriction produces an actual k-linear Ext map.
The maps of the concentrated and shifted coefficients are identities on
their underlying vector spaces; equivariance uses the specified marking. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u
variable {k Λ A Q R B I S T : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}

variable (j : Arrow D P)

instance additiveK : j.restrictK.Additive where
  map_add := by
    intro X Y f g
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        change asClass (j.pullClosed (Closed.ofVector (f.vector + g.vector))) =
          asClass (Closed.ofVector ((j.pullClosed f).vector + (j.pullClosed g).vector))
        exact congrArg asClass (Closed.ext rfl)

instance linearK : Functor.Linear k j.restrictK where
  map_smul := by
    intro X Y f r
    induction f using Quotient.inductionOn with
    | _ f =>
      change asClass (j.pullClosed (Closed.ofVector (r • f.vector))) =
        asClass (Closed.ofVector (r • (j.pullClosed f).vector))
      exact congrArg asClass (Closed.ext rfl)

instance additiveD : j.restrictD.Additive := by
  apply (Localization.functor_additive_iff (L P) (quasi P) j.restrictD).mpr
  rw [j.restrictD_fac]
  infer_instance

instance linearD : Functor.Linear k j.restrictD := by
  apply (Localization.functor_linear_iff (L P) (quasi P) k
    (L P ⋙ j.restrictD) j.restrictD).mp
  rw [j.restrictD_fac]
  infer_instance

variable [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {j} {q : R →ₐ[k] A} (h : j.Over q) (U : RightAct k A S) (W : RightAct k A T)
  (p : ℤ)

include h
def pullConcentrated :
    j.pullObj (concentratedObj P U) ≅ concentratedObj D (inflate q U) where
  hom := asClass ⟨LinearMap.id,⟨fun x a => j.pull_inflated h U a x,
    fun i x hx => by rw [add_zero]; exact hx⟩,fun _ => rfl⟩
  inv := asClass ⟨LinearMap.id,⟨fun x a => (j.pull_inflated h U a x).symm,
    fun i x hx => by rw [add_zero]; exact hx⟩,fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def pullShift :
    j.pullObj (shiftObj P W p) ≅ shiftObj D (inflate q W) p where
  hom := asClass ⟨LinearMap.id,⟨fun x a => j.pull_inflated h W a x,
    fun i x hx => by rw [add_zero]; exact hx⟩,fun _ => rfl⟩
  inv := asClass ⟨LinearMap.id,⟨fun x a => (j.pull_inflated h W a x).symm,
    fun i x hx => by rw [add_zero]; exact hx⟩,fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def restrictExt (ff : j.restrictD.FullyFaithful) :
    LiteralK.Ext P U W p ≃ₗ[k] LiteralK.Ext D (inflate q U) (inflate q W) p :=
  (LinearEquiv.ofBijective (j.restrictD.mapLinearMap k) (ff.map_bijective _ _)).trans
    (Linear.homCongr k ((L D).mapIso (pullConcentrated h U)) ((L D).mapIso (pullShift h W p)))

#print axioms additiveK
#print axioms linearK
#print axioms additiveD
#print axioms linearD
#print axioms pullConcentrated
#print axioms pullShift
#print axioms restrictExt
end HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
end

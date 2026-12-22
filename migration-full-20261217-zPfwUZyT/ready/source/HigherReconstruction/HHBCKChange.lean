import HigherReconstruction.HHBCKShift

/-! Resolution change in the actual localization. A lift is over the
augmentation only up to the displayed degree -1 homotopy, not strictly.
The derived class below is defined without a Keller input. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone

universe u
variable {k A R Q S T : Type u} [Field k] [Ring R] [Algebra k R]
    [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}
    {Y Z : Resolution P U} (hY : iSupIndep Y.dg.weight)
    (hZ : iSupIndep Z.dg.weight) (f : Y.Lift Z) (W : RightAct k R T)

def liftClosed : Closed (resolutionObj Y hY) (resolutionObj Z hZ) where
  f := f.map
  graded := ⟨f.right,fun i x hx => by simpa only [add_zero] using f.grade i x hx⟩
  chain := f.chain

theorem lift_over :
    asClass (liftClosed hY hZ f) ≫ asClass (augmentation Z hZ) =
    asClass (augmentation Y hY) := by
  change asClass ((liftClosed hY hZ f).comp (augmentation Z hZ)) = _
  apply (class_eq_iff _ _).mpr
  refine ⟨-f.aux,⟨fun x q => ?_,fun i x hx => ?_⟩,fun x => ?_⟩
  · change (-f.aux) (Y.dg.action.act q x) = U.act (P.π q) ((-f.aux) x)
    simp only [LinearMap.neg_apply,f.auxRight,map_neg]
  · change (-f.aux) x ∈ (concentrated P U).weight (i + (-1))
    rw [LinearMap.neg_apply,← sub_eq_add_neg]
    exact Submodule.neg_mem _ (f.auxGrade i x hx)
  · change Z.ε (f.map x) - Y.ε x = (0:S) + (-f.aux) (Y.dg.δ x)
    rw [eq_sub_of_add_eq (f.over x),LinearMap.neg_apply,zero_add]
    abel

theorem lift_precompose (p : ℤ) (x : (linearResolved Z W).H p) :
    cohomToK (W:=W) Y hY p ((liftLinear W f).onH p x) =
    asClass (liftClosed hY hZ f) ≫ cohomToK (W:=W) Z hZ p x := by
  obtain ⟨c,rfl⟩ := (LinearMap.range ((linearResolved Z W).boundary p)).mkQ_surjective x
  change asClass (cycleToClosed (W:=W) Y hY p ((liftLinear W f).cycles p c)) =
    asClass ((liftClosed hY hZ f).comp (cycleToClosed (W:=W) Z hZ p c))
  exact congrArg asClass (Closed.ext rfl)

/-- This map needs no resolution theorem: it is the literal fraction,
where the denominator was proved to be a quasi-isomorphism internally. -/
def readFraction (p : ℤ) (x : (linearResolved Y W).H p) :
    (L P).obj (concentratedObj P U) ⟶ (L P).obj (shiftObj P W (p+1)) :=
  (augmentationIso Y hY).inv ≫ (L P).map (cohomToK (W:=W) Y hY p x)

theorem readFraction_over (p : ℤ) (x : (linearResolved Y W).H p) :
    (L P).map (asClass (augmentation Y hY)) ≫ readFraction hY W p x =
    (L P).map (cohomToK (W:=W) Y hY p x) :=
  (augmentationIso Y hY).hom_inv_id_assoc _

theorem readFraction_change (p : ℤ) (x : (linearResolved Z W).H p) :
    readFraction hY W p ((liftLinear W f).onH p x) = readFraction hZ W p x := by
  apply (cancel_epi (augmentationIso Y hY).hom).mp
  rw [augmentationIso_hom, readFraction_over, lift_precompose hY hZ f W,
    ← lift_over hY hZ f, Functor.map_comp, Functor.map_comp,
    Category.assoc, readFraction_over]

theorem readFraction_bijective (p : ℤ) :
    Function.Bijective (readFraction hY W p) := by
  have eq : readFraction hY W p = ⇑(cohomToDerived (W:=W) Y hY p) := by
    funext x
    exact (localized_read_value Y hY _ (resolution_read Y hY _) (cohomToK (W:=W) Y hY p x)).symm
  rw [eq]
  exact (cohomToDerived (W:=W) Y hY p).bijective

#print axioms lift_over
#print axioms lift_precompose
#print axioms readFraction_over
#print axioms readFraction_change
#print axioms readFraction_bijective

end HigherReconstruction.HHBarMap.LiteralK
end

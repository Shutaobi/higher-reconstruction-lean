import HigherReconstruction.HHBCKLinear
import HigherReconstruction.HHBCKChange
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! The comparison in any k-linear realization of the actual localization.
No Hom identification is part of the realization input. All isomorphisms on
Hom spaces below are computed on the literal projective resolution. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone
universe u
variable {k A B R Q S T : Type u} [Field k] [Ring R] [Algebra k R]
    [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {N : Model k B R} {P : DGSide N Q} {U : RightAct k R S}
    {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (E : D P ≌ C) [(L P ⋙ E.functor).Additive] [Functor.Linear k (L P ⋙ E.functor)]
    {Y Z : Resolution P U} (hY : iSupIndep Y.dg.weight) (hZ : iSupIndep Z.dg.weight)
    (W : RightAct k R T)

def resolutionLinear (A₀ : Obj P) :
    (resolutionObj Y hY ⟶ A₀) ≃ₗ[k]
    ((L P ⋙ E.functor).obj (concentratedObj P U) ⟶ (L P ⋙ E.functor).obj A₀) :=
  (LinearEquiv.ofBijective ((L P ⋙ E.functor).mapLinearMap k)
    ((E.fullyFaithfulFunctor.map_bijective _ _).comp (resolution_read Y hY A₀))).trans
    (Linear.homCongr k (E.functor.mapIso (augmentationIso Y hY)) (Iso.refl _))

theorem resolutionLinear_apply (A₀ : Obj P) (f : resolutionObj Y hY ⟶ A₀) :
    resolutionLinear E hY A₀ f =
      E.functor.map ((augmentationIso Y hY).inv ≫ (L P).map f) := by
  change (E.functor.map (augmentationIso Y hY).inv ≫ E.functor.map ((L P).map f)) ≫ 𝟙 _ = _
  rw [Category.comp_id,Functor.map_comp]

def realizedSlice (p : ℤ) :
    (linearResolved Y W).H p ≃ₗ[k]
    ((L P ⋙ E.functor).obj (concentratedObj P U) ⟶
      (L P ⋙ E.functor).obj (shiftObj P W (p+1))) :=
  (cohomToKLinear (Wt:=W) Y hY p).trans (resolutionLinear E hY _)

theorem realizedSlice_apply (p : ℤ) (x : (linearResolved Y W).H p) :
    realizedSlice E hY W p x = E.functor.map (readFraction hY W p x) :=
  resolutionLinear_apply E hY _ (cohomToK (W:=W) Y hY p x)

/-- The p−1 slice computes cohomology in degree p. The only cast is on
the target object for the integer equality (p−1)+1 = p. -/
def realizedExt (p : ℤ) :
    ResolvedH Y W p ≃ₗ[k]
    ((L P ⋙ E.functor).obj (concentratedObj P U) ⟶
      (L P ⋙ E.functor).obj (shiftObj P W p)) :=
  (realizedSlice E hY W (p-1)).trans (Linear.homCongr k (Iso.refl _)
    (eqToIso (congrArg (fun n => (L P ⋙ E.functor).obj (shiftObj P W n)) (sub_add_cancel p 1))))

theorem realizedExt_change (p : ℤ) (x : ResolvedH Z W p) :
    realizedExt E hY W p (transitionLinear Z Y W p x) = realizedExt E hZ W p x := by
  rw [transitionLinear_apply Z Y W p (Resolution.compare Y Z)]
  unfold realizedExt
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,realizedSlice_apply,
    realizedSlice_apply,readFraction_change hY hZ]

def realizedHH (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ) :
    HH M (homActions U W) p ≃ₗ[k]
    ((L P ⋙ E.functor).obj (concentratedObj P U) ⟶
      (L P ⋙ E.functor).obj (shiftObj P W p)) :=
  (eq42ExtLinear (normalResolution P U) W t hm qi p).trans
    (realizedExt E (normal_indep P U) W p)

theorem realizedHH_resolution (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ)
    (x : HH M (homActions U W) p) :
    realizedExt E hY W p (eq42ExtLinear Y W t hm qi p x) =
      realizedHH E W t hm qi p x := by
  rw [← eq42ExtLinear_change (normalResolution P U) Y W t hm qi p x,
    realizedExt_change E hY (normal_indep P U)]
  rfl

#print axioms resolutionLinear
#print axioms realizedSlice_apply
#print axioms realizedExt
#print axioms realizedExt_change
#print axioms realizedHH
#print axioms realizedHH_resolution
end HigherReconstruction.HHBarMap.LiteralK
end

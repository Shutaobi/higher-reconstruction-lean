import HROriginalKMOffRestrictedCoverSnd

/-! Native relative products of two original affine open subschemes
identify the simultaneous inverse images of both opens in the
global relative product. This is proved by universal properties;
pairs of underlying points are not presumed to specify a scheme
fiber-product point. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPairProductIntoGlobal
universe u
variable {X Y B A C W : Scheme.{u}}
variable (f : X ⟶ B) (g : Y ⟶ B) [HasPullback f g]
variable (j : A ⟶ X) (k : C ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
variable (l : W ⟶ A) (r : W ⟶ C)
variable (h : IsPullback l r (j ≫ f) (k ≫ g))

def pairProductIntoGlobal : W ⟶ pullback f g :=
  pullback.lift (l ≫ j) (r ≫ k) (by simpa only [Category.assoc] using h.w)

theorem pairProductIntoGlobal_first :
    pairProductIntoGlobal f g j k l r h ≫ pullback.fst f g = l ≫ j :=
  pullback.lift_fst _ _ _

theorem pairProductIntoGlobal_second :
    pairProductIntoGlobal f g j k l r h ≫ pullback.snd f g = r ≫ k :=
  pullback.lift_snd _ _ _

abbrev PairLeftRestriction : Scheme.{u} := pullback (pullback.fst f g) j

def pairLeftRestrictionToRight : PairLeftRestriction f g j ⟶ Y :=
  pullback.fst (pullback.fst f g) j ≫ pullback.snd f g

theorem pairLeftRestriction_over_base :
    (pullback.snd (pullback.fst f g) j ≫ j) ≫ f = pairLeftRestrictionToRight f g j ≫ g := by
  rw [pullback.condition.symm, pairLeftRestrictionToRight, Category.assoc, Category.assoc, pullback.condition]

def pairProductIntoLeftRestriction : W ⟶ PairLeftRestriction f g j :=
  pullback.lift (pairProductIntoGlobal f g j k l r h) l (pairProductIntoGlobal_first f g j k l r h)

theorem pairProductIntoLeftRestriction_left :
    pairProductIntoLeftRestriction f g j k l r h ≫ pullback.snd (pullback.fst f g) j = l :=
  pullback.lift_snd _ _ _

theorem pairProductIntoLeftRestriction_global :
    pairProductIntoLeftRestriction f g j k l r h ≫ pullback.fst (pullback.fst f g) j =
      pairProductIntoGlobal f g j k l r h :=
  pullback.lift_fst _ _ _

theorem pairProductIntoLeftRestriction_right :
    pairProductIntoLeftRestriction f g j k l r h ≫ pairLeftRestrictionToRight f g j = r ≫ k := by
  rw [pairLeftRestrictionToRight, ← Category.assoc, pairProductIntoLeftRestriction_global,
    pairProductIntoGlobal_second]

theorem pairProduct_intermediate_isPullback :
    IsPullback (pairProductIntoLeftRestriction f g j k l r h) r (pairLeftRestrictionToRight f g j) k := by
  let F := pairProductIntoLeftRestriction f g j k l r h
  let v := pairLeftRestrictionToRight f g j
  let s := pullback.snd (pullback.fst f g) j
  let t := pullback.fst (pullback.fst f g) j
  have w : F ≫ v = r ≫ k := pairProductIntoLeftRestriction_right f g j k l r h
  have test (D : PullbackCone v k) : (D.fst ≫ s) ≫ (j ≫ f) = D.snd ≫ (k ≫ g) := by
    rw [← Category.assoc, Category.assoc (D.fst ≫ s), ← Category.assoc D.fst,
      pairLeftRestriction_over_base f g j, ← Category.assoc, D.condition, Category.assoc]
  let z (D : PullbackCone v k) := h.lift (D.fst ≫ s) D.snd (test D)
  have zl (D : PullbackCone v k) : z D ≫ l = D.fst ≫ s := h.lift_fst _ _ _
  have zr (D : PullbackCone v k) : z D ≫ r = D.snd := h.lift_snd _ _ _
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk w z ?_ zr ?_
  · intro D
    apply pullback.hom_ext
    · have he : z D ≫ pairProductIntoGlobal f g j k l r h = D.fst ≫ t := by
        apply pullback.hom_ext
        · rw [Category.assoc, pairProductIntoGlobal_first, ← Category.assoc, zl,
            Category.assoc, pullback.condition]
          rfl
        · rw [Category.assoc, pairProductIntoGlobal_second, ← Category.assoc, zr]
          exact D.condition.symm
      change (z D ≫ F) ≫ t = D.fst ≫ t
      rw [Category.assoc, pairProductIntoLeftRestriction_global]
      exact he
    · change (z D ≫ F) ≫ s = D.fst ≫ s
      rw [Category.assoc, pairProductIntoLeftRestriction_left, zl]
  · intro D m hm₁ hm₂
    apply h.hom_ext
    · change m ≫ l = z D ≫ l
      rw [zl, ← hm₁, Category.assoc, pairProductIntoLeftRestriction_left]
    · rw [hm₂, zr]

theorem pairProductIntoGlobal_open :
    IsOpenImmersion (pairProductIntoGlobal f g j k l r h) := by
  letI := (pairProduct_intermediate_isPullback f g j k l r h).isOpenImmersion_fst
  rw [← pairProductIntoLeftRestriction_global f g j k l r h]
  infer_instance

#print axioms pairProductIntoGlobal_first
#print axioms pairProductIntoGlobal_second
#print axioms pairProduct_intermediate_isPullback
#print axioms pairProductIntoGlobal_open
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPairProductIntoGlobal

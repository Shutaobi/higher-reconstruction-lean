import HigherReconstruction.HHPrimitiveSequence

/-!
# §4: actual lower-stage pullback

No lift to the critical stage is used. Only the raw lower Taylor
coefficients are required, with the displayed compatibility tested
on retained words, precisely as in StageData.compat. Thus the two
directions of an isomorphism on P_{d−2} already identify both lower
cohomology spaces; there is no top isomorphism hidden here.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


/-- An array padded by arbitrary higher coefficients. The lower action
only sees zeroLift, i.e. the projection to degrees ≥ q+1. -/
structure LowerArrow (M : Model k A R) (N : Model k B R) (q : ℤ) where
  f : Arrays k A B
  gr : Graded M.g N.g f
  st : Strict M.u N.u f
  id0 : M.UnaryOnH0 N f
  compat : ∀ w, Retained M.g (q+1) w →
    barOnStage N.g (q+1) N.m (zeroLift N.g q f (word w)) =
      zeroLift N.g q f (barOnStage M.g (q+1) M.m (word w))

namespace LowerArrow
variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)

theorem projected (z : cochains k X N.g N.u p) (hz : Below N q z) :
    (pull l.gr l.st p z).val = z.val.comp (zeroLift N.g q l.f) := by
  change z.val.comp (expand l.f) = z.val.comp (zeroLift N.g q l.f)
  unfold Below at hz
  conv => lhs; rw [← hz,LinearMap.comp_assoc,stage_expand]
  rfl

include m n in
theorem chain (D : Actions k R X) (z : cochains k X N.g N.u p) (hz : Below N q z) :
    d M D p (pull l.gr l.st p z) = pull l.gr l.st (p+1) (d N D p z) := by
  have lowdef := lower_defect_of_stage_compat M.g N.g (q+1) M.m N.m l.f
    M.nonpos N.nonpos m n M.grade N.grade l.gr l.compat
  have e : z.val.comp (N.b.comp (expand l.f)) = z.val.comp ((expand l.f).comp M.b) := by
    unfold Below at hz
    rw [← sub_eq_zero,← LinearMap.comp_sub,← hz,LinearMap.comp_assoc]
    change z.val.comp ((stage N.g (q+1)).comp
      (defect (expand l.f) (insertionBar M.g M.m) (insertionBar N.g N.m))) = 0
    rw [lowdef,LinearMap.comp_zero]
  have cf : Coal (expand l.f) := expand_is_coalgebra _
  apply Subtype.ext
  change delta M D (z.val.comp (expand l.f)) = (delta N D z.val).comp (expand l.f)
  rw [delta_eq, delta_eq, LinearMap.sub_comp, LinearMap.add_comp,
    conv_pre _ _ _ cf,conv_pre _ _ _ cf,M.τ_expand N l.gr l.id0,
    LinearMap.comp_assoc (expand l.f) N.b,e,LinearMap.comp_assoc (expand l.f) (parity N.g),
    parity_expand l.gr,LinearMap.comp_assoc M.b,LinearMap.comp_assoc (parity M.g)]

def onLow (D : Actions k R X) :
    (lower N D n deep).Hom (lower M D m deep) where
  app p := (pull l.gr l.st p).restrict (fun z hz => below_pull l.gr l.st z hz)
  comm _ z := Subtype.ext (l.chain m n D z.val z.property).symm

def Retracts : Prop :=
  (zeroLift M.g q g.f).comp (zeroLift N.g q l.f) = stage M.g (q+1)

theorem retract (inv : l.Retracts g) (z : cochains k X M.g M.u p) (hz : Below M q z) :
    pull l.gr l.st p (pull g.gr g.st p z) = z := by
  apply Subtype.ext
  rw [l.projected _ (below_pull g.gr g.st z hz),g.projected _ hz,LinearMap.comp_assoc,inv]
  exact hz

def equiv (D : Actions k R X) (inv : l.Retracts g) (inv' : g.Retracts l) (p : ℤ) :
    (lower N D n deep).H p ≃ₗ[k] (lower M D m deep).H p where
  toLinearMap := (l.onLow m n deep D).onH p
  invFun := (g.onLow n m deep D).onH p
  left_inv := by
    intro z
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ z
    apply congrArg (LinearMap.range ((lower N D n deep).boundary p)).mkQ
    exact Subtype.ext (Subtype.ext (g.retract l inv' v.val.val v.val.property))
  right_inv := by
    intro z
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ z
    apply congrArg (LinearMap.range ((lower M D m deep).boundary p)).mkQ
    exact Subtype.ext (Subtype.ext (l.retract g inv v.val.val v.val.property))

#print axioms projected
#print axioms chain
#print axioms retract
#print axioms equiv
end LowerArrow
end HigherReconstruction.HHPrimitive


import HigherReconstruction.D5GeoCompletedChartSectionInsert

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory
universe u v
set_option maxHeartbeats 1050000
set_option maxRecDepth 7500
variable {R : Type u} [CommRing R]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C]
  {L X : C} (j : L ⟶ X) (p : X ⟶ L)
  (h : j ≫ p = 𝟙 L) (glob : Function.Bijective (algebraMap R (End L)))
variable {Γ E : Type u} [Ring Γ] [Algebra R Γ] [Ring E] [Algebra R E]
  (q : Γ ≃ₐ[R] End X) (i : Γ →ₐ[R] E) (hi : Function.Injective i)
local notation "D" => (R × (residualSections R p : Type u))
local notation "σ" => (asSections R j p h glob)

def onImage : i.range ≃ₐ[R] End X :=
  (AlgEquiv.ofInjective i hi).symm.trans q

local notation "f" => (onImage q i hi)

theorem onImage_eval (a : Γ) : f (i.rangeRestrict a) = q a := by
  change q ((AlgEquiv.ofInjective i hi).symm ((AlgEquiv.ofInjective i hi) a)) = q a
  rw [AlgEquiv.symm_apply_apply]

theorem onImage_action :
    (sectionAction j p h glob f).comp i.rangeRestrict = sectionAction j p h glob q := by
  apply AlgHom.ext; intro a
  apply LinearMap.ext; intro z
  apply σ.injective
  change σ (sectionAction j p h glob f (i.rangeRestrict a) z) =
    σ (sectionAction j p h glob q a z)
  rw [action_apply,action_apply,onImage_eval]

theorem onImage_insert (z : D) :
    sectionInsert j p h glob f z = i.rangeRestrict (sectionInsert j p h glob q z) := by
  apply f.injective
  rw [insert_read,onImage_eval,insert_read]

theorem onImage_unit (v : Γ) (mark : q v = p ≫ j) : f (i.rangeRestrict v) = p ≫ j :=
  (onImage_eval q i hi v).trans mark

#print axioms onImage_eval
#print axioms onImage_action
#print axioms onImage_insert
#print axioms onImage_unit
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine

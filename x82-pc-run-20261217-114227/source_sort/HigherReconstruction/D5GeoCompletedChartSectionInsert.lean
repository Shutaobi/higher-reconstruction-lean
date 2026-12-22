import HigherReconstruction.D5GeoCompletedChartSectionAction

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
variable {Γ : Type u} [Ring Γ] [Algebra R Γ] (q : Γ ≃ₐ[R] End X)
local notation "D" => (R × (residualSections R p : Type u))
local notation "σ" => (asSections R j p h glob)
local notation "ρ" => (sectionAction j p h glob q)

def sectionInsert : D →ₗ[R] Γ where
  toFun z := q.symm (p ≫ σ z)
  map_add' x y := by
    change q.symm (p ≫ σ (x+y)) = _
    rw [map_add,Preadditive.comp_add,map_add]
  map_smul' a z := by
    change q.symm (p ≫ σ (a • z)) = a • q.symm (p ≫ σ z)
    rw [map_smul,Linear.comp_smul,map_smul]

local notation "ι" => (sectionInsert j p h glob q)

theorem insert_read (z : D) : q (ι z) = p ≫ σ z := q.apply_symm_apply _

theorem section_lift (z : D) : ρ (ι z) (1,0) = z := by
  apply σ.injective
  rw [action_apply,structural_section,insert_read,collapse_unit j p h]

theorem read_on_column (v : Γ) (mark : q v = p ≫ j) (a : Γ) :
    ι (ρ a (1,0)) = a*v := by
  apply q.injective
  simp only [insert_read,action_apply,structural_section,map_mul,mark,End.mul_def,Category.assoc]

theorem insert_intertwines (a : Γ) (z : D) : ι (ρ a z) = a * ι z := by
  apply q.injective
  simp only [insert_read,action_apply,map_mul,End.mul_def,Category.assoc]

theorem column_image (v : Γ) (mark : q v = p ≫ j) (x : Γ) :
    (∃ z : D, ι z = x) ↔ x*v = x := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [←read_on_column j p h glob q v mark,section_lift]
  · intro hx
    exact ⟨ρ x (1,0),(read_on_column j p h glob q v mark x).trans hx⟩

#print axioms section_lift
#print axioms read_on_column
#print axioms insert_intertwines
#print axioms column_image
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine

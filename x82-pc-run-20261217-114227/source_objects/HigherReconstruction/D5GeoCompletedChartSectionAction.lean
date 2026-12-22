import HigherReconstruction.D5GeoCompletedChartSectionsOfChosenLine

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
local notation "D" => (R × (residualSections R p))
local notation "σ" => (asSections R j p h glob)

def post (a : Γ) : Module.End R D where
  toFun z := (σ).symm (σ z ≫ q a)
  map_add' x y := by
    change (σ).symm (σ (x+y) ≫ q a) = _
    rw [map_add,Preadditive.add_comp,map_add]
  map_smul' r z := by
    change (σ).symm (σ (r • z) ≫ q a) = r • (σ).symm (σ z ≫ q a)
    rw [map_smul,Linear.smul_comp,map_smul]

theorem post_apply (a : Γ) (z : D) :
    σ (post j p h glob q a z) = σ z ≫ q a := (σ).apply_symm_apply _

def sectionAction : Γ →ₐ[R] Module.End R D where
  toFun := post j p h glob q
  map_zero' := by
    apply LinearMap.ext; intro z; apply (σ).injective
    change σ (post j p h glob q 0 z) = σ 0
    rw [post_apply,map_zero,Limits.comp_zero,map_zero]
  map_one' := by
    apply LinearMap.ext; intro z; apply (σ).injective
    change σ (post j p h glob q 1 z) = σ z
    rw [post_apply,map_one,End.one_def,Category.comp_id]
  map_add' a b := by
    apply LinearMap.ext; intro z; apply (σ).injective
    change σ (post j p h glob q (a+b) z) =
      σ (post j p h glob q a z + post j p h glob q b z)
    simp only [post_apply,map_add]
    exact Preadditive.comp_add L X X (σ z) (q a) (q b)
  map_mul' a b := by
    apply LinearMap.ext; intro z; apply (σ).injective
    change σ (post j p h glob q (a*b) z) =
      σ (post j p h glob q a (post j p h glob q b z))
    simp only [post_apply,map_mul,End.mul_def,Category.assoc]
  commutes' r := by
    apply LinearMap.ext; intro z; apply (σ).injective
    change σ (post j p h glob q (algebraMap R Γ r) z) = σ (r • z)
    rw [post_apply,q.commutes,Algebra.algebraMap_eq_smul_one,
      End.one_def,Linear.comp_smul,Category.comp_id,map_smul]

theorem action_apply (a : Γ) (z : D) :
    σ (sectionAction j p h glob q a z) = σ z ≫ q a := post_apply j p h glob q a z

theorem action_marked (v : Γ) (mark : q v = p ≫ j) (z : D) :
    sectionAction j p h glob q v z = (z.1,0) := by
  apply (σ).injective
  have c : σ z ≫ p = algebraMap R (End L) z.1 := component R j p h z
  rw [action_apply,mark,←Category.assoc,c,Algebra.algebraMap_eq_smul_one,
    End.one_def,Linear.smul_comp,Category.id_comp]
  change z.1 • j = z.1 • j + (0 : L ⟶ X)
  rw [add_zero]

#print axioms sectionAction
#print axioms action_apply
#print axioms action_marked
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine

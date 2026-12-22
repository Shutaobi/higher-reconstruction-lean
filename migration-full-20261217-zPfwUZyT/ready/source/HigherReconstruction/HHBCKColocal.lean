import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Types.Basic

/-! A direct Hom criterion in the literal localization. Bijectivity is
proved on actual arrows; there is no calculus-of-fractions axiom. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.Colocal
open CategoryTheory CategoryTheory.Localization.Construction
universe u v
variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) (K : C)

def postBij : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), W f → Function.Bijective (fun a : K ⟶ X => a ≫ f)

def corep : C ⥤ Type v where
  obj X := (K ⟶ X)
  map f := ↾(fun g => g ≫ f)
  map_id := by intro X; funext x; exact Category.comp_id x
  map_comp := by intro X Y Z f g; funext x; exact (Category.assoc x f g).symm

theorem reflects (h : postBij W K) (Y : C) :
    Function.Injective (fun f : K ⟶ Y => W.Q.map f) := by
  have hi : W.IsInvertedBy (corep K) := fun _ _ f hf => (isIso_iff_bijective _).mpr (h f hf)
  intro f g e
  change W.Q.map f = W.Q.map g at e
  have ee : (W.Q ⋙ lift (corep K) hi).map f = (W.Q ⋙ lift (corep K) hi).map g :=
    congrArg (lift (corep K) hi).map e
  rw [fac] at ee
  have hh := congrFun ee (𝟙 K)
  change 𝟙 K ≫ f = 𝟙 K ≫ g at hh
  simpa only [Category.id_comp] using hh

def lifted : MorphismProperty W.Localization :=
  fun X Y f => ∀ a : K ⟶ X.as.obj, ∃ b : K ⟶ Y.as.obj, W.Q.map a ≫ f = W.Q.map b

instance : (lifted W K).IsStableUnderComposition where
  comp_mem := by
    intro X Y Z f g hf hg a
    obtain ⟨b,hb⟩ := hf a
    obtain ⟨c,hc⟩ := hg b
    exact ⟨c, by rw [← Category.assoc,hb,hc]⟩

theorem all_lifted (h : postBij W K) : lifted W K = ⊤ := by
  apply morphismProperty_is_top
  · intro X Y f a
    exact ⟨a ≫ f,(W.Q.map_comp a f).symm⟩
  · intro X Y w hw a
    obtain ⟨b,hb⟩ := (h w hw).surjective a
    change b ≫ w = a at hb
    refine ⟨b,?_⟩
    rw [← hb,Functor.map_comp,Category.assoc]
    exact (congrArg (fun m => W.Q.map b ≫ m) (wIso w hw).hom_inv_id).trans
      (Category.comp_id _)

theorem hom_bijective (h : postBij W K) (Y : C) :
    Function.Bijective (fun f : K ⟶ Y => W.Q.map f) := by
  refine ⟨reflects W K h Y,?_⟩
  intro f
  have z : lifted W K f := by rw [all_lifted W K h]; exact MorphismProperty.top_apply _
  obtain ⟨b,e⟩ := z (𝟙 K)
  refine ⟨b,?_⟩
  change W.Q.map (𝟙 K) ≫ f = W.Q.map b at e
  rw [Functor.map_id,Category.id_comp] at e
  exact e.symm

#print axioms reflects
#print axioms all_lifted
#print axioms hom_bijective
end HigherReconstruction.HHBarMap.Colocal
end

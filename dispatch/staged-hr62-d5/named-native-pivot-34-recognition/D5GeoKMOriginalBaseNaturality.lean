import D5GeoKMNamedPrincipalLocalizationPushout

/-! Transfer a map from the same base along a literal naturality
square, with the concrete original rings kept out of elaboration. -/
namespace HigherReconstruction.D5Contact.HROriginalBaseNaturality
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable {R X Y X' Y' : C}

theorem preserveBaseViaNaturality (u : R ⟶ X) (v : R ⟶ Y) (u' : R ⟶ X') (v' : R ⟶ Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y') (e : X ⟶ X') (e' : Y ⟶ Y')
    (ht : u ≫ f = v) (hl : u ≫ e = u') (hb : u' ≫ f' = v') (hs : e ≫ f' = f ≫ e') :
    v ≫ e' = v' := by
  rw [← ht, Category.assoc, ← hs, ← Category.assoc, hl, hb]

#print axioms preserveBaseViaNaturality
end HigherReconstruction.D5Contact.HROriginalBaseNaturality

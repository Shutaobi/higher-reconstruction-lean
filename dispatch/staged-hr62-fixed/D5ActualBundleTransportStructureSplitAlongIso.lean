import D5ActualBundleTransportAlongIso
import D5ActualCechSameCoverMarkedGlobal

/-! Carry the given original split structure sheaf summand to
the same transported bundle. The structure-sheaf identification
for the given scheme isomorphism is an explicit input. The
transported projector is exactly the image of the old one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportAlongIso_structureSplit
    (ε : X ≅ Y) {T : Y.Modules}
    (o : (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) ≅ nativeStructureModule X)
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (e₀ : T ⟶ T) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    ∃ (j' : nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj T)
      (p' : (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X),
      j' ≫ p' = 𝟙 _ ∧ p' ≫ j' = (nativeActualBundleTransportAlongIso ε).map e₀ := by
  let F := nativeActualBundleTransportAlongIso ε
  refine ⟨o.inv ≫ F.map j, F.map p ≫ o.hom, ?_, ?_⟩
  · calc
      _ = o.inv ≫ F.map (j ≫ p) ≫ o.hom := by simp only [Functor.map_comp, Category.assoc]
      _ = _ := by rw [split, Functor.map_id, Category.id_comp, o.inv_hom_id]
  · calc
      _ = F.map p ≫ (o.hom ≫ o.inv) ≫ F.map j := by simp only [Category.assoc]
      _ = _ := by rw [o.hom_inv_id, Category.id_comp, ← Functor.map_comp, mark]

#print axioms nativeActualBundleTransportAlongIso_structureSplit
end HigherReconstruction.D5ActualAffine
end

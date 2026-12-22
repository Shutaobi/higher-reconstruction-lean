import D5ActualAtlasSectionsGluing

/-! Restrict the literal local generator to the same intersection.
A coordinate on that intersection reduces agreement to a scalar
identity; only the strictly ordered pairs need a separate check. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [LinearOrder I]
variable (V : I → X.Opens) (L : X.Modules) (s : ∀ a, chartSections (V a) L)

theorem nativeActualSections_compatible_from_strict_pairs
    (check : ∀ a b : I, a < b →
      L.val.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (s a) =
      L.val.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (s b)) :
    TopCat.Presheaf.IsCompatible L.val.presheaf V s := by
  intro a b
  rcases lt_trichotomy a b with hab | hab | hba
  · exact check a b hab
  · subst b
    rfl
  · let e : V a ⊓ V b ⟶ V b ⊓ V a := homOfLE (inf_comm (V a) (V b)).le
    have h := congrArg (fun z : chartSections (V b ⊓ V a) L => L.val.presheaf.map e.op z)
      (check b a hba).symm
    change L.val.presheaf.map e.op
        (L.val.presheaf.map (homOfLE (inf_le_right : V b ⊓ V a ≤ V a)).op (s a)) =
      L.val.presheaf.map e.op
        (L.val.presheaf.map (homOfLE (inf_le_left : V b ⊓ V a ≤ V b)).op (s b)) at h
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← L.val.presheaf.map_comp, ← L.val.presheaf.map_comp] at h
    exact h

structure NativeActualLineScalarPairRead (a b : I) where
  coordinate : chartSections (V a ⊓ V b) L ≃ₗ[chartRing (V a ⊓ V b)] chartRing (V a ⊓ V b)
  f : chartRing (V a ⊓ V b)
  g : chartRing (V a ⊓ V b)
  left_read : coordinate (L.val.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (s a)) = f
  right_read : coordinate (L.val.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (s b)) = g
  scale : f = g

theorem nativeActualLineGenerators_compatible_of_scalarPairs
    (reads : ∀ a b : I, a < b → NativeActualLineScalarPairRead V L s a b) :
    TopCat.Presheaf.IsCompatible L.val.presheaf V s := by
  apply nativeActualSections_compatible_from_strict_pairs V L s
  intro a b hab
  let z := reads a b hab
  exact z.coordinate.injective (z.left_read.trans (z.scale.trans z.right_read.symm))

#print axioms nativeActualSections_compatible_from_strict_pairs
#print axioms nativeActualLineGenerators_compatible_of_scalarPairs
end HigherReconstruction.D5ActualAffine
end

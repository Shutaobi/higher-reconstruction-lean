import HigherReconstruction.D5GeoTilting

/-! The tilting hypotheses of the printed regular-scheme source follow from
the ordinary derived-module model: its genuinely conservative RHom(U,-),
its canonical regular-module/cohomology Hom comparisons, and the fact that
a derived module is zero when all its cohomology vanishes. We do not assume
Detects on the geometric U. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Generation
open CategoryTheory CategoryTheory.Limits
universe u v w x z
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{x} D] [HasZeroMorphisms C]

theorem nativeActualTiltsFromRegularDerivedCohomology81
    (S : ℤ → C ⥤ C) (U : C) (F : C ⥤ D) [F.ReflectsIsomorphisms]
    (H : ℤ → D → Type z)
    (read : ∀ i : ℤ, ∀ V : C, (U ⟶ (S i).obj V) ≃ H i (F.obj V))
    (hZero : ∀ Z : D, (∀ i : ℤ, Subsingleton (H i Z)) → IsZero Z)
    (hRegular : ∀ i : ℤ, i ≠ 0 → Subsingleton (H i (F.obj U))) :
    Tilts S U := by
  refine ⟨?_, ?_⟩
  · intro V h
    exact reflects F (hZero (F.obj V)
      (fun i => (Equiv.subsingleton_congr (read i V)).mp (h i)))
  · intro i hi
    exact (Equiv.subsingleton_congr (read i U)).mpr (hRegular i hi)

#print axioms nativeActualTiltsFromRegularDerivedCohomology81
end HigherReconstruction.D5Contact.Formal.Geometry.Generation
end

import D5ActualOriginalCechSectionCoefficientMorphism

/-! Actual coefficient maps on the same ordered six-cover: lifting
on every genuine window in a fixed degree gives a cochain lift.
No surjectivity of sections on a nonaffine open is implicit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules}
variable (g : M ⟶ N) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCochainsOnMorphism_surjective_of_windowSections
    (n : ℕ)
    (surj : ∀ s : Intersection 6 n,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective (fun x : chartSections W M => g.val.app (op W) x)) :
    Function.Surjective (fun c : NativeD5OriginalCechSectionSlots K M V n =>
      nativeD5OriginalCechCochainsOnMorphism K g V n c) := by
  intro z
  have hlift (s : Intersection 6 n) :
      ∃ y : NativeD5OriginalCechSectionCoefficient K M V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K g V s.val y = z s := by
    obtain ⟨y, hy⟩ := surj s (z s)
    exact ⟨y, (nativeD5OriginalCechCoefficientOnMorphism_read K g V s.val y).trans hy⟩
  choose y hy using hlift
  exact ⟨y, funext hy⟩

#print axioms nativeD5OriginalCechCochainsOnMorphism_surjective_of_windowSections
end HigherReconstruction.D5ActualAffine
end

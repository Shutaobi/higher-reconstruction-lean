import D5ActualSectionsEndQCLocalization

/-! Multiplication of actual sheaf End sections commutes with
the same localized face: both maps read the same product on
actual restricted sections, so the verified uniqueness applies. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualEndLocalization_preserves_mul
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules)
    (S : Submonoid (X.presheaf.obj (op U)))
    (ring : NativeActualRingLocalizes U W h S)
    (sections : NativeActualModuleLocalizes U W h T S)
    (F : NativeActualEndLocalization U W h T S)
    (f g : NativeActualEndOnOpen T U) :
    F.map (f * g) = F.map f * F.map g := by
  obtain ⟨_, _, unique⟩ :=
    nativeActualSectionEnd_existsUnique_on_localizedOpen U W h T S ring sections (f * g)
  refine (unique _ (F.reads (f * g))).trans ((unique _ ?_).symm)
  intro x
  let q := nativeActualSectionsRestriction U W h T
  change F.map f (F.map g (q x)) = q (f (g x))
  calc
    _ = F.map f (q (g x)) :=
      congrArg (fun z : chartSections W T => F.map f z) (F.reads g x)
    _ = q (f (g x)) := F.reads f (g x)

#print axioms nativeActualEndLocalization_preserves_mul
end HigherReconstruction.D5ActualAffine
end

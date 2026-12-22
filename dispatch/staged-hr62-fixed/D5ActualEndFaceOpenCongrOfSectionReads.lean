import D5ActualEndOpenEqualityTransport

/-! A face whose endomorphism is known on restricted sections can be
read by the actual localization on literally equal opens. This is
the localization uniqueness principle, with the same rings and T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B]

theorem nativeActualEndFace_map_openCongr_of_sectionReads
    (a : B →+* chartRing (⊤ : X.Opens)) (T : X.Modules)
    {U V U' V' : X.Opens} (h : V ≤ U) (h' : V' ≤ U')
    (sameU : U = U') (sameV : V = V')
    (S : Submonoid (X.presheaf.obj (op U')))
    (ringLoc : NativeActualRingLocalizes U' V' h' S)
    (modLoc : NativeActualModuleLocalizes U' V' h' T S)
    (L : NativeActualEndLocalization U' V' h' T S)
    (f : NativeActualEndOnOpen T U) (g : NativeActualEndOnOpen T V)
    (natural : ∀ x : chartSections U T,
      g (nativeActualSectionsRestriction U V h T x) = nativeActualSectionsRestriction U V h T (f x)) :
    L.map (nativeActualEndOpenAlgebraCongr a T sameU f) =
      nativeActualEndOpenAlgebraCongr a T sameV g := by
  subst U'
  subst V'
  change L.map f = g
  obtain ⟨_, _, unique⟩ :=
    nativeActualSectionEnd_existsUnique_on_localizedOpen U V h' T S ringLoc modLoc f
  exact (unique _ (L.reads f)).trans ((unique _ natural).symm)

#print axioms nativeActualEndFace_map_openCongr_of_sectionReads
end HigherReconstruction.D5ActualAffine
end

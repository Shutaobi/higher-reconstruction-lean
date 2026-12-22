import HR67SameFCanonicalUnitMarkedRestrictionIso

/-! The top section of the chosen marked trivialization is the very
unit section of the same L restriction, including after one actual
sheaf map on that same curve. No direct-image morphism is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
universe u
variable {X C : Scheme.{u}} (i : C ⟶ X) {L : X.Modules} {LC P : C.Modules}
variable (e : nativeStructureModule X ≅ L)
  (η : NativeActualRelativeSectionUnit i L LC) (hη : η.IsCanonicalPullbackUnit)

theorem nativeSameFCanonicalUnitMarkedRestriction_comp_topUnit (u : LC ⟶ P) :
    (((nativeSameFCanonicalUnitMarkedRestrictionIso i e η hη).hom ≫ u).val.app
        (op (⊤ : C.Opens))).hom (1 : chartRing (⊤ : C.Opens)) =
      (u.val.app (op (⊤ : C.Opens))).hom (η.pulledUnitSection e.hom) := by
  let j := (nativeSameFCanonicalUnitMarkedRestrictionIso i e η hη).hom
  have h := congrArg
    (fun ξ : NativeActualRelativeSectionUnit i (nativeStructureModule X) LC =>
      ξ.nat.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))
    (nativeSameFCanonicalUnitMarkedRestrictionIso_hom_reads i e η hη)
  change j.val.app (op (⊤ : C.Opens)) (i.appTop.hom (1 : chartRing (⊤ : X.Opens))) =
      η.pulledUnitSection e.hom at h
  rw [map_one] at h
  exact congrArg (fun z : chartSections (⊤ : C.Opens) LC => (u.val.app (op (⊤ : C.Opens))).hom z) h

#print axioms nativeSameFCanonicalUnitMarkedRestriction_comp_topUnit
end HigherReconstruction.D5ActualAffine
end

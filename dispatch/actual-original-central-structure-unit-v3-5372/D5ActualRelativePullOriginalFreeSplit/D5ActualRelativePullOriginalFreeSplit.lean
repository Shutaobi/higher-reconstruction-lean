import D5ActualRelativeStructureUnitCanonical
import D5ActualRelativeSectionUnitMarkedSummand

/-! The pullback of the original two split arrows along the same
canonical bundle unit. It produces the literal j'/p' reads needed
by the checked time-cut projector, rather than supposing another
split on the central restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}

abbrev pullOriginalFreeInclusion
    (η : NativeActualRelativeSectionUnit g T T') (j : nativeStructureModule X ⟶ T) :
    nativeStructureModule Y ⟶ T' :=
  η.pulledUnitInclusion j

def pullOriginalFreeProjection
    (η : NativeActualRelativeSectionUnit g T T') (hη : η.IsCanonicalPullbackUnit)
    (p : T ⟶ nativeStructureModule X) : T' ⟶ nativeStructureModule Y :=
  η.fromCanonical ((nativeActualRelativeStructureUnit g).precomposeOriginalModule p) hη

theorem pullOriginalFreeInclusion_reads
    (η : NativeActualRelativeSectionUnit g T T') (j : nativeStructureModule X ⟶ T)
    (W : X.Opens) (r : chartRing W) :
    (η.pullOriginalFreeInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      η.nat.app (op W) (j.val.app (op W) r) :=
  η.pulledUnitInclusion_reads j W r

theorem pullOriginalFreeProjection_reads
    (η : NativeActualRelativeSectionUnit g T T') (hη : η.IsCanonicalPullbackUnit)
    (p : T ⟶ nativeStructureModule X) (W : X.Opens) (x : chartSections W T) :
    (η.pullOriginalFreeProjection hη p).val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) =
      (g.app W).hom (p.val.app (op W) x) := by
  have h : η.postcompose (η.pullOriginalFreeProjection hη p) =
      (nativeActualRelativeStructureUnit g).precomposeOriginalModule p :=
    η.fromCanonical_reads ((nativeActualRelativeStructureUnit g).precomposeOriginalModule p) hη
  exact congrArg (fun ξ : NativeActualRelativeSectionUnit g T (nativeStructureModule Y) =>
    ξ.nat.app (op W) x) h

theorem pullOriginalFreeInclusion_projection
    (η : NativeActualRelativeSectionUnit g T T') (hη : η.IsCanonicalPullbackUnit)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    η.pullOriginalFreeInclusion j ≫ η.pullOriginalFreeProjection hη p = 𝟙 _ := by
  apply η.pulledUnitInclusion_retract j p (η.pullOriginalFreeProjection hη p) split
  intro x
  exact η.pullOriginalFreeProjection_reads hη p ⊤ x

#print axioms pullOriginalFreeInclusion_reads
#print axioms pullOriginalFreeProjection_reads
#print axioms pullOriginalFreeInclusion_projection
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end

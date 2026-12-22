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

def pullOriginalFreeInclusion
    (η : NativeActualRelativeSectionUnit g T T') (j : nativeStructureModule X ⟶ T) :
    nativeStructureModule Y ⟶ T' :=
  (nativeActualRelativeStructureUnit g).fromCanonical (η.precomposeOriginalModule j)
    (nativeActualRelativeStructureUnit_isCanonical g)

def pullOriginalFreeProjection
    (η : NativeActualRelativeSectionUnit g T T') (hη : η.IsCanonicalPullbackUnit)
    (p : T ⟶ nativeStructureModule X) : T' ⟶ nativeStructureModule Y :=
  η.fromCanonical ((nativeActualRelativeStructureUnit g).precomposeOriginalModule p) hη

theorem pullOriginalFreeInclusion_reads
    (η : NativeActualRelativeSectionUnit g T T') (j : nativeStructureModule X ⟶ T)
    (W : X.Opens) (r : chartRing W) :
    (η.pullOriginalFreeInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      η.nat.app (op W) (j.val.app (op W) r) := by
  let unit := nativeActualRelativeStructureUnit g
  have h : unit.postcompose (η.pullOriginalFreeInclusion j) = η.precomposeOriginalModule j :=
    unit.fromCanonical_reads (η.precomposeOriginalModule j) (nativeActualRelativeStructureUnit_isCanonical g)
  exact congrArg (fun ξ : NativeActualRelativeSectionUnit g (nativeStructureModule X) T' =>
    ξ.nat.app (op W) r) h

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
  let W : X.Opens := ⊤
  let V := g ⁻¹ᵁ W
  let jp := η.pullOriginalFreeInclusion j
  let pp := η.pullOriginalFreeProjection hη p
  have h1 : jp.val.app (op V) (1 : chartRing V) =
      η.nat.app (op W) (j.val.app (op W) (1 : chartRing W)) := by
    have h := η.pullOriginalFreeInclusion_reads j W (1 : chartRing W)
    rw [map_one] at h
    exact h
  have hv : pp.val.app (op V) (jp.val.app (op V) (1 : chartRing V)) = (1 : chartRing V) := by
    rw [h1, η.pullOriginalFreeProjection_reads hη p W,
      nativeStructureModule_actualSplit_unit T j p split W, map_one]
  apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule Y)
  have ht : V = (⊤ : Y.Opens) :=
    le_antisymm le_top (nativeRelativeUnitTopLe g)
  change pp.val.app (op (⊤ : Y.Opens)) (jp.val.app (op (⊤ : Y.Opens)) (1 : chartRing (⊤ : Y.Opens))) =
    (1 : chartRing (⊤ : Y.Opens))
  simpa only [ht] using hv

#print axioms pullOriginalFreeInclusion_reads
#print axioms pullOriginalFreeProjection_reads
#print axioms pullOriginalFreeInclusion_projection
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end

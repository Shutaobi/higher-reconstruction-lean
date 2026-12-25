import HigherReconstruction.PaperJoins.Sec081NativeLineIsoFromCompatibleResidueGenerators81
import D5ActualRelativeStructureUnitCanonical
import D5ActualRelativeSectionUnitMarkedSummand
import D5ActualPublishedCentralSameOriginalAtlas

/-! The literal original six-chart line, followed by its *actual*
pullback unit to the named arc or central surface. The ordinary
pullback of a trivial line is proved by the universal property, rather
than supplied as another chosen line isomorphism. Its geometric
instance is the relative top exterior differential sheaf and the
standard smooth base-change map (arbitrary Cartan arc allowed). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace NativeActualRelativeSectionUnit
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U T : X.Modules} {M : Y.Modules}

/-- Precomposition by an actual sheaf iso is bijective on semilinear
relative units, using the same section presheaves. -/
def nativeActualPrecomposeIsoUnitEquiv81 (e : U ≅ T) (P : Y.Modules) :
    NativeActualRelativeSectionUnit g T P ≃ NativeActualRelativeSectionUnit g U P where
  toFun η := η.precomposeOriginalModule e.hom
  invFun ξ := ξ.precomposeOriginalModule e.inv
  left_inv η := by
    apply eq_of_nat
    ext W x
    have h : e.hom.val.app W (e.inv.val.app W x) = x :=
      congrArg (fun f : T ⟶ T => f.val.app W x) e.inv_hom_id
    change η.nat.app W (e.hom.val.app W (e.inv.val.app W x)) = η.nat.app W x
    rw [h]
  right_inv ξ := by
    apply eq_of_nat
    ext W x
    have h : e.inv.val.app W (e.hom.val.app W x) = x :=
      congrArg (fun f : U ⟶ U => f.val.app W x) e.hom_inv_id
    change ξ.nat.app W (e.inv.val.app W (e.hom.val.app W x)) = ξ.nat.app W x
    rw [h]

theorem nativeActualCanonicalPullbackUnitOfPrecomposeIso81
    (η : NativeActualRelativeSectionUnit g T M) (hη : η.IsCanonicalPullbackUnit)
    (e : U ≅ T) :
    (η.precomposeOriginalModule e.hom).IsCanonicalPullbackUnit := by
  intro P
  let E := nativeActualPrecomposeIsoUnitEquiv81 (g := g) e P
  have he : (fun f : M ⟶ P => (η.precomposeOriginalModule e.hom).postcompose f) =
      E ∘ (fun f : M ⟶ P => η.postcompose f) := by
    funext f
    apply eq_of_nat
    ext W x
    rfl
  rw [he]
  exact E.bijective.comp (hη P)

end NativeActualRelativeSectionUnit

/-- Pullback of a trivialized ordinary line along the actual morphism g.
Only the genuine canonical pullback unit of the line is input; the
comparison with the literal target structure sheaf is constructed. -/
def nativeActualPullbackOfTrivialLine81
    {X Y : Scheme.{u}} {g : Y ⟶ X}
    {L : X.Modules} {P : Y.Modules}
    (e : nativeStructureModule X ≅ L)
    (η : NativeActualRelativeSectionUnit g L P) (hη : η.IsCanonicalPullbackUnit) :
    nativeStructureModule Y ≅ P :=
  NativeActualRelativeSectionUnit.canonicalComparison
    (nativeActualRelativeStructureUnit g) (η.precomposeOriginalModule e.hom)
    (nativeActualRelativeStructureUnit_isCanonical g)
    (NativeActualRelativeSectionUnit.nativeActualCanonicalPullbackUnitOfPrecomposeIso81 η hη e)

open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMCompletedAffineOverIndependentOld
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalPublishedCentralCut
variable (K : Type u) [Field K] [CharZero K]

theorem nativeOriginalKMOldResidueAtlas_cover81 :
    (⨆ a, nativeD5IndependentOldOrderedAtlas K a) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := independentOldWireSixCover_points K x
  obtain ⟨b, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5IndependentOldOrderedAtlas K) b
  change x ∈ Set.range (independentOldWireSixIncl K (nativeD5SixChartIndex b)).base
  exact ⟨y, hy⟩

/-- A genuine relative canonical line given by its six literal original
KM residue generators. The result is an actual structure module iso
on the same original scheme, with no additional atlas or geometry. -/
theorem nativeOriginalKMOldRelativeLineIso81 (L : (independentOldRawScheme K).Modules)
    (s : NativeActualCompatibleLineGenerators81 L (nativeD5IndependentOldOrderedAtlas K)) :
    ∃ e : nativeStructureModule (independentOldRawScheme K) ≅ L, ∀ a,
      e.hom.val.app (op (nativeD5IndependentOldOrderedAtlas K a))
        (1 : chartRing (nativeD5IndependentOldOrderedAtlas K a)) = s.gen a :=
  nativeActualLineIsoOfCompatibleGenerators81 L (nativeD5IndependentOldOrderedAtlas K)
    (nativeOriginalKMOldResidueAtlas_cover81 K) s

/-- Any actual pullback of this very line (in particular over the
published arc, or over its actual completed/central pullback) has a
trivialization, not an independent degree-zero structure iso input. -/
theorem nativeOriginalKMRelativeLinePullback81
    (L : (independentOldRawScheme K).Modules)
    (s : NativeActualCompatibleLineGenerators81 L (nativeD5IndependentOldOrderedAtlas K))
    {Y : Scheme.{u}} (g : Y ⟶ independentOldRawScheme K) (P : Y.Modules)
    (η : NativeActualRelativeSectionUnit g L P) (hη : η.IsCanonicalPullbackUnit) :
    Nonempty (nativeStructureModule Y ≅ P) := by
  obtain ⟨e,_⟩ := nativeOriginalKMOldRelativeLineIso81 K L s
  exact ⟨nativeActualPullbackOfTrivialLine81 e η hη⟩

#print axioms NativeActualRelativeSectionUnit.nativeActualPrecomposeIsoUnitEquiv81
#print axioms NativeActualRelativeSectionUnit.nativeActualCanonicalPullbackUnitOfPrecomposeIso81
#print axioms nativeActualPullbackOfTrivialLine81
#print axioms nativeOriginalKMOldResidueAtlas_cover81
#print axioms nativeOriginalKMOldRelativeLineIso81
#print axioms nativeOriginalKMRelativeLinePullback81
end HigherReconstruction.D5ActualAffine
end

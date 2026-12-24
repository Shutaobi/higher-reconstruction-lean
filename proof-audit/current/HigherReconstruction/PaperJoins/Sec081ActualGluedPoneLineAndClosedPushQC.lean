import D5ActualSchemeAffineQCFullSubcategory
import HigherReconstruction.PaperJoins.Sec081ActualMinusOneFromCompatibleNativeDescent
import HigherReconstruction.PaperJoins.Sec081ActualOMinusOneDerivedCechOnSameOriginalClosedCurve

/-! The given effective rank-one gluing on the actual two native charts
is a QC sheaf by the existing pointwise split criterion. The only
external direct-image port is Stacks 01LC specialized to a closed
immersion (qcqs), acting on the literal pushforward. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut
universe u
set_option autoImplicit false

variable (K : Type u) [Field K]
local instance originalQCLineChartOpen81 (b : Bool) : IsOpenImmersion (lineInclude K b) :=
  lineInclude_isOpen K b

/-- Both maps on every subopen come from the same given descent frame. -/
def actualGluedPoneLineFreeRetract81
    {L : (markedP1 K).Modules}
    (F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L)
    (b : Bool) : NativeActualChartFreeRetract L (lineInclude K b).opensRange (Fin 1) where
  inclusion W h :=
    { toFun := fun x _ => F.localFrame b W h x
      map_add' := by intro x y; funext j; exact map_add (F.localFrame b W h) x y
      map_smul' := by intro a x; funext j; exact map_smul (F.localFrame b W h) a x }
  projection W h := (F.localFrame b W h).symm.toLinearMap.comp (LinearMap.proj 0)
  split W h x := (F.localFrame b W h).symm_apply_apply x
  readInclusion {V W} hVU hWV x j :=
    F.natural b V W hVU hWV x
  readProjection {V W} hVU hWV x := by
    apply (F.localFrame b W (hWV.trans hVU)).injective
    change F.localFrame b W (hWV.trans hVU)
      (L.val.map (homOfLE hWV).op ((F.localFrame b V hVU).symm (x 0))) =
      F.localFrame b W (hWV.trans hVU)
        ((F.localFrame b W (hWV.trans hVU)).symm
          (((markedP1 K).presheaf.map (homOfLE hWV).op).hom (x 0)))
    rw [F.natural b V W hVU hWV, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem actualGluedPoneLineAffineQC81
    {L : (markedP1 K).Modules}
    (F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L) :
    nativeActualAffineQC (markedP1 K) L := by
  apply nativeActualAffineQC_of_pointwiseSplit
  apply nativeActualPointwiseSplit_top_of_cover
    (fun b : Bool => (lineInclude K b).opensRange)
    (markedP1StdCover K).iSup_opensRange
  intro b x hx
  exact ⟨(lineInclude K b).opensRange, le_rfl, hx, 1, ⟨actualGluedPoneLineFreeRetract81 K F b⟩⟩

/-- Stacks 01LC on a closed immersion, with the concrete underlying
closed/stalk-surjective definition used by the original geometry.
This is only the QC predicate of the actual sheaf direct image,
not any derived cohomology, zero, vanishing or detection statement. -/
def NativeClosedDirectImageAffineQC81 : Prop :=
  ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) (L : X.Modules),
    Topology.IsClosedEmbedding g.base →
    (∀ x, Function.Surjective (g.stalkMap x).hom) →
    nativeActualAffineQC X L →
    nativeActualAffineQC Y ((nativeSameFActualModuleDirectImageFunctor g).obj L)

variable [CharZero K] (c i : K) (hi : i^2=-1) (r : Fin 4)

theorem actualCentralPonePushAffineQC81
    (closedPB : NativeClosedScalarPullback81.{u})
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (L : (markedP1 K).Modules)
    (F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L) :
    nativeActualAffineQC (publishedCompletedCentralSurface K c i hi)
      (actualCentralExceptionalPoneMinusOnePush81 c i hi r L) := by
  obtain ⟨closed,onto⟩ := actualCentralOriginalExceptionalPone_isClosed81 c i hi r closedPB
  exact qcPush (actualCentralOriginalExceptionalPone81 c i hi r) L closed onto
    (actualGluedPoneLineAffineQC81 K F)

#print axioms actualGluedPoneLineFreeRetract81
#print axioms actualGluedPoneLineAffineQC81
#print axioms actualCentralPonePushAffineQC81
end HigherReconstruction.D5ActualAffine
end

import HigherReconstruction.PaperJoins.Sec081ActualCentralOriginalNonzeroAcyclicFromNativePone
/-! The exact central exceptional curve test to which a QC-derived generator
is applied, inside the ambient derived category. The gluing witness gives
the provenance of the actual rank-one line before push-forward. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u v w
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i^2 = -1) (r : Fin 4)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


/-- Test-only detection on the same actual glued exceptional line.
No detection claim is made about other ambient derived objects. -/
def NativeCentralExceptionalPoneTestDetection81
    {D : Type v} [Category.{w} D] (embed : (publishedCompletedCentralSurface K c i hi).Modules⥤D) (S : ℤ→D⥤D)
    (V : (publishedCompletedCentralSurface K c i hi).Modules) : Prop :=
  ∀ (L : (markedP1 K).Modules)
    (_F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L),
    let Z := embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L)
    (∀ n : ℤ, Subsingleton (embed.obj V ⟶ (S n).obj Z)) → IsZero Z

#print axioms NativeCentralExceptionalPoneTestDetection81
end HigherReconstruction.D5ActualAffine
end

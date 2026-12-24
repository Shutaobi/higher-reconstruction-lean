import HigherReconstruction.PaperJoins.Sec081ActualMinusOneFromCompatibleNativeDescent
import HigherReconstruction.PaperJoins.Sec081ActualOMinusOneDerivedCechOnSameOriginalClosedCurve
import HigherReconstruction.PaperJoins.Sec081ActualCentralGeneratorRankOneAndDetectedAcyclicOTestForcesNonprojective
import D5ActualPublishedCentralEndFromOriginalTilting

/-! The ordinary ACTUAL Γ(V) on the ACTUAL central surface is
nonprojective, using its one natural End comparison and original O
rank-one marking. There is no assumption of an identified exceptional
object, chosen sheaf or chosen acyclic Hom groups. The test sheaf and
its actual Čech frames are produced by arbitrary compatible rank-one
descent on the native marked line, and then pushed along the original
closed curve morphism. The only independent line-bundle/derived
external inputs are that general descent and the same-push affine
Čech comparison on its actually glued output. -/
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

local notation "Y" => publishedCompletedCentralSurface K c i hi

/-- The comparison applies to ANY effective gluing of the exact
compatible O(-1) datum along the SAME i, with the named frames
extracted from that gluing. This is precisely the standard derived
affine Čech calculation for i_* of a locally free line, with its 0
and 1 targets the actual Čech cohomology, not assumed zero. -/
def NativeCentralExceptionalPoneAffineCechComparison81
    {D : Type v} [Category.{w} D] (embed : (Y).Modules⥤D) (S : ℤ→D⥤D) : Prop :=
    ∀ (L : (markedP1 K).Modules)
      (F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L),
      Nonempty (ActualCentralExceptionalPoneMinusOneDerivedCech81.{u,v,w,0} c i hi r embed S L
        (actualMarkedPoneMinusOneFramesFromGlued81 K F))

/-- The literal closed-curve gluing produces the precise nonzero object
of the SAME derived category tested by the structural structure sheaf.
This is an existence theorem on the real i_* O(-1), not an assumed
acyclic object. The rank-one detector at the original geometry consumer
applies directly, using its own actual Γ module and local finite instance. -/
theorem originalCentralActualNonzeroAcyclicObjectFromNativePone81
    {D : Type v} [Category.{w} D] [Preadditive D]
    (embed : (Y).Modules⥤D) [Functor.Additive embed] [embed.ReflectsIsomorphisms]
    (S : ℤ→D⥤D)
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed S) :
    ∃ Z : D, (∀ n : ℤ, Subsingleton (embed.obj (nativeStructureModule Y) ⟶ (S n).obj Z)) ∧
      ¬ IsZero Z := by
  obtain ⟨L,⟨F⟩⟩ := descent (actualMinusOneCompatibleDescentDatum81 K)
  let frames := actualMarkedPoneMinusOneFramesFromGlued81 K F
  let Z := embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L)
  obtain ⟨cech⟩ := comparison L F
  have acyclic : ∀ n : ℤ, Subsingleton (embed.obj (nativeStructureModule Y) ⟶ (S n).obj Z) :=
    actualCentralExceptionalPoneMinusOnePush_derivedAcyclic81 c i hi r embed S L frames cech
  have nonzero : ¬ IsZero Z :=
    actualCentralExceptionalPoneMinusOnePush_derivedNonzero81 c i hi r embed closedPB L frames
  exact ⟨Z,acyclic,nonzero⟩

#print axioms originalCentralActualNonzeroAcyclicObjectFromNativePone81
end HigherReconstruction.D5ActualAffine
end

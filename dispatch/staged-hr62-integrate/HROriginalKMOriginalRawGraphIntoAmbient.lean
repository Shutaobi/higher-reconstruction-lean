import HROriginalKMOriginalRawAmbientGlue
import HROriginalKMOriginalRawAmbientPairAlignment
import HROriginalKMOriginalGraphGluingUniversal

/-! Map the same native six-chart graph to the independently glued
32-chart literal ambient. The raw graph/ambient left and right
pullbacks use the actual original transition legs and therefore glue
the literal quotient inclusions, not just their images on points. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphIntoAmbient

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalGraphGluingUniversal HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawAmbientPairAlignment
universe u
variable (K : Type u) [Field K] [CharZero K]

def asOriginalRawProjectiveFrame (a : OriginalPublishedFrameIndex) : RawOriginalProjectiveFrame :=
  ⟨a.1, a.2⟩

def originalRawFrameToGluedAmbient (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ⟶ literalOriginalRawAmbient K :=
  originalRawFrameClosureInclusion K a.1 a.2 ≫ literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a)

theorem originalRawFrameToGluedAmbient_compatible (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫ originalRawFrameToGluedAmbient K a =
      originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawFrameToGluedAmbient K b := by
  let x := asOriginalRawProjectiveFrame a
  let y := asOriginalRawProjectiveFrame b
  let q := originalRawGraphPairToAmbient K a.1 b.1 a.2 b.2
  let l := originalPublishedRawPair_left K a.1 b.1 a.2 b.2
  let r := originalPublishedRawPair_right K a.1 b.1 a.2 b.2
  have hL := (originalRawGraphPair_left_ambient_pullback K a.1 b.1 a.2 b.2).w
  have hR := (originalRawGraphPair_right_ambient_pullback K a.1 b.1 a.2 b.2).w
  have hA := (literalOriginalRawAmbientPairPullback K x y).w
  change l ≫ originalRawFrameClosureInclusion K a.1 a.2 ≫ literalOriginalRawAmbientIncl K x =
    r ≫ originalRawFrameClosureInclusion K b.1 b.2 ≫ literalOriginalRawAmbientIncl K y
  calc
    _ = q ≫ originalRawAmbientPairIncl K x y ≫ literalOriginalRawAmbientIncl K x := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ literalOriginalRawAmbientIncl K x) hL
    _ = q ≫ ((originalRawAmbientPairSwitch K x y ≫ originalRawAmbientPairIncl K y x) ≫
        literalOriginalRawAmbientIncl K y) := congrArg (fun z => q ≫ z) hA
    _ = _ := by
      simpa only [Category.assoc] using
        (congrArg (fun z => z ≫ literalOriginalRawAmbientIncl K y) hR).symm

def originalRawGraphToGluedAmbient : literalSixChartScheme K ⟶ literalOriginalRawAmbient K :=
  originalGraphGlueHom K (originalRawFrameToGluedAmbient K) (originalRawFrameToGluedAmbient_compatible K)

theorem originalRawGraphToGluedAmbient_reads (a : OriginalPublishedFrameIndex) :
    actualRawFrameIntoSix K a.1 a.2 ≫ originalRawGraphToGluedAmbient K =
      originalRawFrameToGluedAmbient K a :=
  originalGraphGlueHom_reads K (originalRawFrameToGluedAmbient K) (originalRawFrameToGluedAmbient_compatible K) a

theorem originalRawGraphToGluedAmbient_pair_cartesian (a b : OriginalPublishedFrameIndex) :
    IsPullback (originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
      (originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawFrameClosureInclusion K b.1 b.2)
      (actualRawFrameIntoSix K a.1 a.2 ≫ originalRawGraphToGluedAmbient K)
      (literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame b)) := by
  let x := asOriginalRawProjectiveFrame a
  let y := asOriginalRawProjectiveFrame b
  have hᵣ := (originalRawGraphPair_right_ambient_pullback K a.1 b.1 a.2 b.2).w
  rw [originalRawGraphToGluedAmbient_reads, hᵣ]
  exact (originalRawGraphPair_left_ambient_pullback K a.1 b.1 a.2 b.2).paste_vert
    (literalOriginalRawAmbientPairPullback K x y)

#print axioms originalRawFrameToGluedAmbient_compatible
#print axioms originalRawGraphToGluedAmbient_reads
#print axioms originalRawGraphToGluedAmbient_pair_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphIntoAmbient

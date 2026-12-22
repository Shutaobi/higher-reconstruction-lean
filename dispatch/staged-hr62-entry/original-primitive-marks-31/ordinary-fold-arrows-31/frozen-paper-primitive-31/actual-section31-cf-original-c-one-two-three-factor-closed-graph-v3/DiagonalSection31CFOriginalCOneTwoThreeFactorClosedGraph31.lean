import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoThreeFactorProjection31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureCompact31
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-! The one actual chamber homeomorphism onto the closed graph of its
three retained factors. This combines the native compactness and the
global injectivity of the specified projection, not a claim that a
topological closure has automatically become a corner atlas. -/
noncomputable section
open Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31OriginalEllipsoid_t2Space31 (J : Type) [Fintype J] :
    T2Space (CF31ARRTWEllipsoid J) := by
  have h : IsEmbedding (fun z : CF31ARRTWEllipsoid J => z.val) :=
    ⟨⟨rfl⟩, fun x y e => Subtype.ext e⟩
  exact h.t2Space

local instance (J : Type) [Fintype J] : T2Space (CF31ARRTWEllipsoid J) :=
  cf31OriginalEllipsoid_t2Space31 J

def cf31COneTwoThreeFactorOpenGraph31 : Set CF31COneTwoThreeCoordinates31 :=
  Set.range (fun U : CFConfPlus31 ℝ 0 2 =>
    cf31COneTwoThreeFactor31 (cf31ARRTWOpenEllipsoid31 U))

def cf31COneTwoThreeFactorClosed31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    CF31COneTwoThreeCoordinates31 := cf31COneTwoThreeFactor31 w.val

theorem cf31COneTwoThreeFactorClosed_embedding31 :
    IsClosedEmbedding cf31COneTwoThreeFactorClosed31 := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  have hc : Continuous cf31COneTwoThreeFactorClosed31 :=
    cf31COneTwoThreeFactor_continuous31.comp continuous_subtype_val
  exact hc.isClosedEmbedding (fun x y h =>
    Subtype.ext (cf31COneTwoThreeFactor_injOn31 x.property y.property h))

theorem cf31COneTwoThreeFactor_closedRange31 :
    Set.range cf31COneTwoThreeFactorClosed31 = closure cf31COneTwoThreeFactorOpenGraph31 := by
  have hopen : cf31COneTwoThreeFactorOpenGraph31 ⊆ Set.range cf31COneTwoThreeFactorClosed31 := by
    rintro _ ⟨U,rfl⟩
    exact ⟨⟨cf31ARRTWOpenEllipsoid31 U,subset_closure ⟨U,rfl⟩⟩,rfl⟩
  have he : cf31COneTwoThreeFactorOpenGraph31 =
      cf31COneTwoThreeFactor31 '' Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2)) := by
    ext z
    constructor
    · rintro ⟨U,rfl⟩
      exact ⟨cf31ARRTWOpenEllipsoid31 U,⟨U,rfl⟩,rfl⟩
    · rintro ⟨_,⟨U,rfl⟩,rfl⟩
      exact ⟨U,rfl⟩
  apply Set.Subset.antisymm _ (closure_minimal hopen cf31COneTwoThreeFactorClosed_embedding31.isClosed_range)
  rintro _ ⟨w,rfl⟩
  rw [he]
  exact image_closure_subset_closure_image cf31COneTwoThreeFactor_continuous31
    ⟨w.val,w.property,rfl⟩

def cf31COneTwoThreeFactorHomeomorph31 :
    (cf31ARRTWOpenEllipsoidClosure31 0 2) ≃ₜ
      (closure cf31COneTwoThreeFactorOpenGraph31) :=
  cf31COneTwoThreeFactorClosed_embedding31.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr cf31COneTwoThreeFactor_closedRange31)

theorem cf31COneTwoThreeFactorHomeomorph_read31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    (cf31COneTwoThreeFactorHomeomorph31 w).val = cf31COneTwoThreeFactor31 w.val := rfl

#print axioms cf31COneTwoThreeFactorClosed_embedding31
#print axioms cf31COneTwoThreeFactor_closedRange31
#print axioms cf31COneTwoThreeFactorHomeomorph_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

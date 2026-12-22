import HROriginalKMOriginalRawLiteralPair
import HROriginalKMOriginalRawAmbientOtherLeg
import HROriginalKMOriginalRawAmbientCycle

/-! Both genuine published raw graph legs are the pullbacks of the
matching actual ambient legs, for all four choices of first side.
The sole transport between two descriptors is their proven equality;
no identification with the named six-chart model is used. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientPairAlignment

open UniversalResidual HROriginalKMRawAllExactPullbacks HROriginalKMRawVVExactPullback
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientExactSwitch HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientResidualPullback HROriginalKMOriginalRawAmbientMixedPullback
open HROriginalKMOriginalRawAmbientTransitionSquares HROriginalKMOriginalRawAmbientOtherLeg
universe u
variable (K : Type u) [Field K]

private theorem originalRawAmbientPair_cast_reads (p q : RawAmbientDescriptor) (h : p = q) :
    eqToHom (congrArg (rawAmbientDescriptorSpec K) h) ≫ rawAmbientDescriptorIncl K q =
      rawAmbientDescriptorIncl K p := by
  subst q
  simp only [eqToHom_refl, Category.id_comp]

theorem originalRawAmbientPair_right_read (a b : RawOriginalProjectiveFrame) :
    originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a =
      rawAmbientExactSwitch K a b (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1 ≫
        originalRawAmbientPairIncl K a b := by
  unfold originalRawAmbientPairSwitch rawAmbientDescriptorSwitch originalRawAmbientPairIncl
  rw [Category.assoc, originalRawAmbientPair_cast_reads K _ _ (originalRawAmbientPairDescriptor_symm a b)]

variable [CharZero K]

def originalRawGraphPairToAmbient : (s t : Bool) → (f g : Fin 4 → Bool) →
    originalPublishedRawPair K s t f g ⟶
      rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor ⟨s,f⟩ ⟨t,g⟩)
  | false, false, f, g => originalRawResidualGraphToAmbient K false f (originalVFrameDiff f g)
  | true, true, f, g => originalRawResidualGraphToAmbient K true f (originalVFrameDiff f g)
  | false, true, f, g => originalRawMixedGraphToAmbient K false f (originalVFrameDiff f g)
  | true, false, f, g => originalRawMixedGraphToAmbient K true f (originalVFrameDiff f g)

theorem originalRawGraphPair_left_ambient_pullback (s t : Bool) (f g : Fin 4 → Bool) :
    IsPullback (originalPublishedRawPair_left K s t f g) (originalRawGraphPairToAmbient K s t f g)
      (originalRawFrameClosureInclusion K s f) (originalRawAmbientPairIncl K ⟨s,f⟩ ⟨t,g⟩) := by
  cases s <;> cases t
  · exact originalRawResidualGraph_ambient_pullback K false f (originalVFrameDiff f g)
  · exact originalRawMixedGraph_whole_ambient_pullback K false f (originalVFrameDiff f g)
  · exact originalRawMixedGraph_whole_ambient_pullback K true f (originalVFrameDiff f g)
  · exact originalRawResidualGraph_ambient_pullback K true f (originalVFrameDiff f g)

theorem originalRawGraphPair_right_ambient_pullback (s t : Bool) (f g : Fin 4 → Bool) :
    IsPullback (originalPublishedRawPair_right K s t f g) (originalRawGraphPairToAmbient K s t f g)
      (originalRawFrameClosureInclusion K t g)
      (originalRawAmbientPairSwitch K ⟨s,f⟩ ⟨t,g⟩ ≫ originalRawAmbientPairIncl K ⟨t,g⟩ ⟨s,f⟩) := by
  rw [originalRawAmbientPair_right_read]
  have h := originalFrameDiff_reverse_subset f g
  cases s <;> cases t
  · exact originalRawSameGraph_other_ambient_pullback K false f g (originalVFrameDiff f g) h
  · exact originalRawMixedGraph_other_ambient_pullback K false true f g (originalVFrameDiff f g) (by decide) h
  · exact originalRawMixedGraph_other_ambient_pullback K true false f g (originalVFrameDiff f g) (by decide) h
  · exact originalRawSameGraph_other_ambient_pullback K true f g (originalVFrameDiff f g) h

#print axioms originalRawAmbientPair_right_read
#print axioms originalRawGraphPair_left_ambient_pullback
#print axioms originalRawGraphPair_right_ambient_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientPairAlignment

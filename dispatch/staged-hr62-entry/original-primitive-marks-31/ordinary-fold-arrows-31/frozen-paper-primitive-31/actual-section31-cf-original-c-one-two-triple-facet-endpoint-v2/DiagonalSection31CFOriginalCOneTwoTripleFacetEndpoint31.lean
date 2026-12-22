import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSideAmbientEndpoint31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoThreeFactorClosedGraph31
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Existence of the two genuine invariant triple facets on the same
original compact chamber at every point of the actual half-ellipse.
The inward limit lies in the closed ambient image of that chamber,
proved using genuine compactness. No smoothness, relative openness, or
source Stokes assertion is inferred from this endpoint membership. -/
noncomputable section
open Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoSideAmbientEndpoint_lift31 (j : Fin 2) (u v : ℝ) (hv : 0 ≤ v)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    ∃ w : cf31ARRTWOpenEllipsoidClosure31 0 2,
      cf31COneTwoSideAmbientStrip31 (cf31COneTwoThreeFactorClosed31 w) =
        cf31COneTwoSideAmbientEndpoint31 j u v := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  let f : cf31ARRTWOpenEllipsoidClosure31 0 2 → CF31COneTwoSideAmbient31 :=
    cf31COneTwoSideAmbientStrip31 ∘ cf31COneTwoThreeFactorClosed31
  have hf : Continuous f := cf31COneTwoSideAmbientStrip_continuous31.comp
    (cf31COneTwoThreeFactor_continuous31.comp continuous_subtype_val)
  have hc : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  have hsub : cf31COneTwoSideAmbientStrip31 '' cf31COneTwoThreeFactorOpenGraph31
      ⊆ Set.range f := by
    intro b hb
    rcases hb with ⟨y,hy,he⟩
    have hy' : y ∈ Set.range cf31COneTwoThreeFactorClosed31 := by
      rw [cf31COneTwoThreeFactor_closedRange31]
      exact subset_closure hy
    obtain ⟨w,hw⟩ := hy'
    exact ⟨w,(congrArg cf31COneTwoSideAmbientStrip31 hw).trans he⟩
  have h : cf31COneTwoSideAmbientEndpoint31 j u v ∈
      closure (cf31COneTwoSideAmbientStrip31 '' cf31COneTwoThreeFactorOpenGraph31) :=
    cf31COneTwoSideAmbientEndpoint_memClosure31 j u v hv hE
  exact (closure_minimal hsub hc) h

theorem cf31COneTwoTripleFacet_exists31 (j : Fin 2) (u v : ℝ) (hv : 0 ≤ v)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    ∃ w : cf31ARRTWOpenEllipsoidClosure31 0 2,
      let s := cf31COneTwoGroundSide31 j
      cf31COneTwoParentX31 w.val = s*cf31COneTwoTripleFaceGroundGap31/2 ∧
      cf31COneTwoParentH31 w.val = 0 ∧ cf31COneTwoParentD31 w.val = cf31COneTwoTripleFaceGroundGap31 ∧
      let z := w.val (cf31COneTwoTriple31 j)
      z.val (cf31COneTwoTripleUpper31 j) = (u/3,v) ∧
      z.val (cf31COneTwoTripleLower31 j) = (u/3,-v) ∧
      z.val (cf31COneTwoTripleGround31 j) = (-2*u/3,0) := by
  obtain ⟨w,hw⟩ := cf31COneTwoSideAmbientEndpoint_lift31 j u v hv hE
  refine ⟨w,?_⟩
  let s := cf31COneTwoGroundSide31 j
  let x := s*cf31COneTwoTripleFaceGroundGap31/2
  let d := cf31COneTwoTripleFaceGroundGap31
  have eP (i : CFDoubleLabels31 0 2) :
      cf31COneTwoParentAt31 w.val i = cf31COneTwoSideParentSlots31 x 0 d ⟨i,Finset.mem_univ _⟩ :=
    congrArg (fun t : CF31COneTwoSideAmbient31 => t.1 ⟨i,Finset.mem_univ _⟩) hw
  have ea : cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 = (x/2,0) := eP _
  have eg0 : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 0) = (-x/2-d/2,0) := by
    have eg := eP (cf31COneTwoGround31 0)
    have eg' : cf31COneTwoParentRawGround31 x d 0 = -x/2-d/2 := by
      unfold cf31COneTwoParentRawGround31
      have e : ((0:Fin 2).val : ℝ) = 0 := by norm_num
      rw [e]
      ring
    exact eg.trans (congrArg (fun g : ℝ => (g,(0:ℝ))) eg')
  have eg1 : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 1) = (-x/2+d/2,0) := by
    have eg := eP (cf31COneTwoGround31 1)
    have eg' : cf31COneTwoParentRawGround31 x d 1 = -x/2+d/2 := by
      unfold cf31COneTwoParentRawGround31
      have e : ((1:Fin 2).val : ℝ) = 1 := by norm_num
      rw [e]
      ring
    exact eg.trans (congrArg (fun g : ℝ => (g,(0:ℝ))) eg')
  have eT (i : CF31COneTwoTripleSlots31 j) : (w.val (cf31COneTwoTriple31 j)).val i =
      cf31COneTwoSideTripleSlots31 j (u,v) i := by
    have H : (w.val (cf31COneTwoTriple31 j)).val i =
        cf31COneTwoSideTripleSlots31 j (cf31COneTwoInwardLabelledTripleLimit31 j j u v) i :=
      congrArg (fun t : CF31COneTwoSideAmbient31 => t.2 j i) hw
    rw [cf31COneTwoInwardLabelledTripleLimit31,if_pos rfl] at H
    exact H
  have eh : cf31COneTwoParentH31 w.val = 0 := congrArg Prod.snd ea
  refine ⟨?_,eh,?_,eT (cf31COneTwoTripleUpper31 j),
    eT (cf31COneTwoTripleLower31 j),eT (cf31COneTwoTripleGround31 j)⟩
  · unfold cf31COneTwoParentX31
    rw [ea,eg0,eg1]
    change x/2-((-x/2-d/2)+(-x/2+d/2))/2 = x
    ring
  · unfold cf31COneTwoParentD31
    rw [eg0,eg1]
    change (-x/2+d/2)-(-x/2-d/2) = d
    ring

#print axioms cf31COneTwoSideAmbientEndpoint_lift31
#print axioms cf31COneTwoTripleFacet_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

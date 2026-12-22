import HigherReconstruction.HRMarkedCFRealFaceFactorGraphs31

/-! One tag for each literal vertex of the actual real boundary: a
coordinate in the inner factor if it belongs to the collision, and its
original normalized outer-factor coordinate otherwise. The outer
marked ground is the literal contraction, not an arbitrary index. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

abbrev CFRealInnerVertex31 := Fin F.aerials.card ⊕ Fin F.grounds.card
abbrev CFRealOuterVertex31 := Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)

def cfRealOuterMark31 : CFRealOuterVertex31 F := .inr (L.og.symm none)

def cfRealInsertionTag31 (v : Vertex b m) : CFRealInnerVertex31 F ⊕ CFRealOuterVertex31 F :=
  if h : inside F.aerials F.grounds v then
    .inl (cfInsideTarget31 F L v h)
  else
    .inr (cfDecodeOutsideTarget31 F L v)

theorem cfRealInsertionTag_innerSource31 (e : ↥F.inner) :
    cfRealInsertionTag31 F L (.inl e.val.1) = .inl (.inl (cfDecodeInnerArc31 F L e).1) := by
  have h : e.val.1 ∈ F.aerials := (Finset.mem_filter.mp e.property).2.1
  simp [cfRealInsertionTag31,inside,h,cfInsideTarget31,cfDecodeInnerArc31]

theorem cfRealInsertionTag_innerTarget31 (e : ↥F.inner) :
    cfRealInsertionTag31 F L e.val.2 = .inl (cfDecodeInnerArc31 F L e).2 := by
  have h : inside F.aerials F.grounds e.val.2 := (Finset.mem_filter.mp e.property).2.2
  simp [cfRealInsertionTag31,h,cfDecodeInnerArc31]

theorem cfRealOuterTagCollapsed31 (v : Vertex b m) :
    Sum.elim (fun _ => cfRealOuterMark31 F L) id (cfRealInsertionTag31 F L v) =
      cfDecodeOutsideTarget31 F L v := by
  by_cases h : inside F.aerials F.grounds v
  · simp [cfRealInsertionTag31,cfDecodeOutsideTarget31,cfRealOuterMark31,h]
  · simp [cfRealInsertionTag31,h]

theorem cfRealOuterTagSource31 (e : ↥(cfRealFaceOuterArcset31 F)) :
    cfDecodeOutsideTarget31 F L (.inl e.val.1) = .inl (cfDecodeOutsideArc31 F L e).1 := by
  have h : e.val.1 ∉ F.aerials := (Finset.mem_filter.mp e.property).2
  simp [cfDecodeOutsideTarget31,inside,h,cfDecodeOutsideArc31]

#print axioms cfRealInsertionTag_innerSource31
#print axioms cfRealInsertionTag_innerTarget31
#print axioms cfRealOuterTagCollapsed31
#print axioms cfRealOuterTagSource31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

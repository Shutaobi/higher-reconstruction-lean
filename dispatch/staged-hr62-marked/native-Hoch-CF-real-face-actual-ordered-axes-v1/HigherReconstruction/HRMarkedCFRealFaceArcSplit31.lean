import HigherReconstruction.HRMarkedCFRealFaceArcPartition31

/-! The two factor arc sets are the actual disjoint parts of the parent
graph. Keeping the source membership in the inverse specifies the
partition independently of any analytic chart or orientation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

abbrev CFRealFaceSplitArc31 := ↥F.inner ⊕ ↥(cfRealFaceOuterArcset31 F)

def cfRealFaceArcJoin31 : CFRealFaceSplitArc31 F → ↥G.arcs :=
  Sum.elim (fun i => ⟨i.val,(Finset.mem_filter.mp i.property).1⟩)
    (fun i => ⟨i.val,(Finset.mem_filter.mp i.property).1⟩)

def cfRealFaceArcCut31 (h : F.Clean) (i : ↥G.arcs) : CFRealFaceSplitArc31 F :=
  if p : i.val.1 ∈ F.aerials then
    .inl ⟨i.val,Finset.mem_filter.mpr ⟨i.property,p,by
      by_contra q
      exact h.2.1 i ⟨p,q⟩⟩⟩
  else
    .inr ⟨i.val,Finset.mem_filter.mpr ⟨i.property,p⟩⟩

def cfRealFaceArcSplit31 (h : F.Clean) : CFRealFaceSplitArc31 F ≃ ↥G.arcs where
  toFun := cfRealFaceArcJoin31 F
  invFun := cfRealFaceArcCut31 F h
  left_inv := by
    intro i
    cases i with
    | inl i =>
      have hi : i.val.1 ∈ F.aerials := (Finset.mem_filter.mp i.property).2.1
      change cfRealFaceArcCut31 F h
        (⟨i.val,(Finset.mem_filter.mp i.property).1⟩ : ↥G.arcs) = Sum.inl i
      simp only [cfRealFaceArcCut31,dif_pos hi]
      exact congrArg Sum.inl (Subtype.ext rfl)
    | inr i =>
      have hi : i.val.1 ∉ F.aerials := (Finset.mem_filter.mp i.property).2
      change cfRealFaceArcCut31 F h
        (⟨i.val,(Finset.mem_filter.mp i.property).1⟩ : ↥G.arcs) = Sum.inr i
      simp only [cfRealFaceArcCut31,dif_neg hi]
      exact congrArg Sum.inr (Subtype.ext rfl)
  right_inv := by
    intro i
    apply Subtype.ext
    by_cases p : i.val.1 ∈ F.aerials
    · simp [cfRealFaceArcCut31,cfRealFaceArcJoin31,p]
    · simp [cfRealFaceArcCut31,cfRealFaceArcJoin31,p]

theorem cfRealFaceArcSplit_left31 (h : F.Clean) (i : ↥F.inner) :
    ((cfRealFaceArcSplit31 F h) (.inl i)).val = i.val := rfl

theorem cfRealFaceArcSplit_right31 (h : F.Clean) (i : ↥(cfRealFaceOuterArcset31 F)) :
    ((cfRealFaceArcSplit31 F h) (.inr i)).val = i.val := rfl

#print axioms cfRealFaceArcSplit31
#print axioms cfRealFaceArcSplit_left31
#print axioms cfRealFaceArcSplit_right31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

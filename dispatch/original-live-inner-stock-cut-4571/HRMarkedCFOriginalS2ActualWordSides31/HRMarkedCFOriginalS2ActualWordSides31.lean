import HigherReconstruction.HRMarkedCFOriginalS2FactorIncomingWords31

/-! The actual grouped inside and refilled outside words have the
original source sets. The inside word also has all its original
targets inside, not just a matching number of endpoints. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}

theorem cfOriginalS2InnerWord_source31 (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (w : CFActualColouredArc31 b m I) (hw : w ∈ cfOriginalS2InnerParentColouredWord31 F L h ci) :
    w.1.1 ∈ F.aerials := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  change ((cfRealActualAxes31 F L h) (.inl i)).val.1 ∈ F.aerials
  rw [cfOriginalS2InnerSource31 F L h i]
  exact (L.ia (((cfActualInnerFactor31 F L h).factor.edge i).1)).property

theorem cfOriginalS2InnerWord_target31 (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (w : CFActualColouredArc31 b m I) (hw : w ∈ cfOriginalS2InnerParentColouredWord31 F L h ci) :
    inside F.aerials F.grounds w.1.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact (cfRealActualAxis_inside31 F L h i).2

theorem cfOriginalS2OuterWord_source31 (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (w : CFActualColouredArc31 b m I) (hw : w ∈ cfOriginalS2OuterParentColouredWord31 F L h u co) :
    w.1.1 ∉ F.aerials := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  have hs := cfOriginalS2RefilledAxis_source31 F L h u (.inr i)
  change (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 = ((cfRealActualAxes31 F L h) (.inr i)).val.1 at hs
  change (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 ∉ F.aerials
  rw [hs,cfOriginalS2OutsideSource31 F L h i]
  exact (L.oa (((cfActualOutsideFactor31 F L h).factor.edge i).1)).property

#print axioms cfOriginalS2InnerWord_source31
#print axioms cfOriginalS2InnerWord_target31
#print axioms cfOriginalS2OuterWord_source31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

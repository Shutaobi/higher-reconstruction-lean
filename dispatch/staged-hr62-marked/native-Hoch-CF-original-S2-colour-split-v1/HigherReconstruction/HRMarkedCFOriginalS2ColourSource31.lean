import HigherReconstruction.HRMarkedCFOriginalS2ColourSplit31

/-! Each actual parent source is on exactly one side of the clean
contraction. Distinguish this original decomposition from arbitrary
choices of new targets for the already specified outside arrows. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1200000

theorem cfOriginalS2Source_has_inner31 (a : ↥G.arcs) (s : a.val.1 ∈ F.aerials) :
    ∃ i : CFOriginalS2InnerAxis31 F L h, (cfRealActualAxes31 F L h) (.inl i) = a := by
  obtain ⟨u,rfl⟩ := (cfRealActualAxes31 F L h).surjective a
  cases u with
  | inl i => exact ⟨i,rfl⟩
  | inr i => exact (cfRealActualAxis_outside31 F L h i s).elim

theorem cfOriginalS2Source_has_outer31 (a : ↥G.arcs) (s : a.val.1 ∉ F.aerials) :
    ∃ i : CFOriginalS2OutsideAxis31 F L h, (cfRealActualAxes31 F L h) (.inr i) = a := by
  obtain ⟨u,rfl⟩ := (cfRealActualAxes31 F L h).surjective a
  cases u with
  | inl i => exact (s (cfRealActualAxis_inside31 F L h i).1).elim
  | inr i => exact ⟨i,rfl⟩

theorem cfOriginalS2InnerSource_eq31 (i : CFOriginalS2InnerAxis31 F L h)
    (q : Fin F.aerials.card) :
    ((cfRealActualAxes31 F L h) (.inl i)).val.1 = (L.ia q).val ↔
      ((cfActualInnerFactor31 F L h).factor.edge i).1 = q := by
  rw [cfOriginalS2InnerSource31]
  exact ⟨fun e => L.ia.injective (Subtype.ext e),fun e => congrArg (fun j => (L.ia j).val) e⟩

theorem cfOriginalS2OutsideSource_eq31 (i : CFOriginalS2OutsideAxis31 F L h)
    (q : Fin (b+1-F.aerials.card)) :
    ((cfRealActualAxes31 F L h) (.inr i)).val.1 = (L.oa q).val ↔
      ((cfActualOutsideFactor31 F L h).factor.edge i).1 = q := by
  rw [cfOriginalS2OutsideSource31]
  exact ⟨fun e => L.oa.injective (Subtype.ext e),fun e => congrArg (fun j => (L.oa j).val) e⟩

#print axioms cfOriginalS2Source_has_inner31
#print axioms cfOriginalS2Source_has_outer31
#print axioms cfOriginalS2InnerSource_eq31
#print axioms cfOriginalS2OutsideSource_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

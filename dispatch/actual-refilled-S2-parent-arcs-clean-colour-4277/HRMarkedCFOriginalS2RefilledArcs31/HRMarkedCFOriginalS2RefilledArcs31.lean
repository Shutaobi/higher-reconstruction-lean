import HigherReconstruction.HRMarkedCFOriginalS2RefillParent31

/-! Match the reconstructed parent's actual arrows to the original
parent's actual arrows through the same inside/outside axes. This
preserves every original source; only allowed target reattachments
have changed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

def cfOriginalS2RefilledAxisEquiv31 (u : CFOriginalS2RefillSelection31 F L h) :
    CFRealActualAxes31 F L h ≃ ↥(cfOriginalS2RefilledCodim31 F L h u).arcs := by
  refine Equiv.ofBijective (fun i => ⟨cfOriginalS2RefillAllArc31 F L h u i,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) ?_
  constructor
  · intro i j e
    exact cfOriginalS2RefillAllArc_injective31 F L h u (congrArg Subtype.val e)
  · intro a
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp a.property
    exact ⟨i,Subtype.ext e⟩

theorem cfOriginalS2RefilledAxis_val31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFRealActualAxes31 F L h) :
    ((cfOriginalS2RefilledAxisEquiv31 F L h u) i).val = cfOriginalS2RefillAllArc31 F L h u i := rfl

theorem cfOriginalS2RefilledAxis_source31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFRealActualAxes31 F L h) :
    ((cfOriginalS2RefilledAxisEquiv31 F L h u) i).val.1 = ((cfRealActualAxes31 F L h) i).val.1 := by
  cases i with
  | inl j => rfl
  | inr j => exact cfOriginalS2RefillOutsideArc_source31 F L h j (u j)

def cfOriginalS2RefilledArcs31 (u : CFOriginalS2RefillSelection31 F L h) :
    ↥G.arcs ≃ ↥(cfOriginalS2RefilledCodim31 F L h u).arcs :=
  (cfRealActualAxes31 F L h).symm.trans (cfOriginalS2RefilledAxisEquiv31 F L h u)

theorem cfOriginalS2RefilledArcs_source31 (u : CFOriginalS2RefillSelection31 F L h)
    (a : ↥G.arcs) :
    ((cfOriginalS2RefilledArcs31 F L h u) a).val.1 = a.val.1 := by
  rw [cfOriginalS2RefilledArcs31,Equiv.trans_apply,cfOriginalS2RefilledAxis_source31,
    Equiv.apply_symm_apply]

#print axioms cfOriginalS2RefilledAxisEquiv31
#print axioms cfOriginalS2RefilledAxis_val31
#print axioms cfOriginalS2RefilledAxis_source31
#print axioms cfOriginalS2RefilledArcs_source31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

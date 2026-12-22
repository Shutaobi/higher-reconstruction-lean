import HigherReconstruction.HRMarkedCFOriginalS2RefilledArcs31
import HigherReconstruction.HRMarkedCFOriginalS2OccurrenceProduct31

/-! Refilling the outside target changes no source or colour or
occurrence count. This is a comparison on the actual original and
refilled codimension-one graphs, not an identity of vertex counts. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

variable {I : Type} [Fintype I]

def cfOriginalS2RefilledColour31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : ↥G.arcs → Option I) : ↥(cfOriginalS2RefilledCodim31 F L h u).arcs → Option I :=
  fun a => c ((cfOriginalS2RefilledArcs31 F L h u).symm a)

omit [Fintype I] in
theorem cfOriginalS2RefilledColour_read31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : ↥G.arcs → Option I) (a : ↥G.arcs) :
    cfOriginalS2RefilledColour31 F L h u c ((cfOriginalS2RefilledArcs31 F L h u) a) = c a := by
  rw [cfOriginalS2RefilledColour31,Equiv.symm_apply_apply]

def cfOriginalS2RefilledColourFibreEquiv31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : ↥G.arcs → Option I) (r : Option I) (q : Fin (b+1)) :
    CFOriginalS2ParentColourFibre31 c r q ≃
      CFOriginalS2ParentColourFibre31 (cfOriginalS2RefilledColour31 F L h u c) r q := by
  let e := cfOriginalS2RefilledArcs31 F L h u
  refine
    { toFun := fun a => ⟨e a.val,⟨(cfOriginalS2RefilledArcs_source31 F L h u a.val).trans a.property.1,
        (cfOriginalS2RefilledColour_read31 F L h u c a.val).trans a.property.2⟩⟩
      invFun := fun a => ⟨e.symm a.val,?_⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a.val) }
  have hs : (e (e.symm a.val)).val.1 = (e.symm a.val).val.1 :=
    cfOriginalS2RefilledArcs_source31 F L h u (e.symm a.val)
  rw [e.apply_symm_apply] at hs
  exact ⟨hs.symm.trans a.property.1,a.property.2⟩

theorem cfOriginalS2RefilledOccurrences_eq31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : ↥G.arcs → Option I) :
    cfOriginalS2ParentOccurrences31 (cfOriginalS2RefilledColour31 F L h u c) =
      cfOriginalS2ParentOccurrences31 c := by
  unfold cfOriginalS2ParentOccurrences31
  refine Finset.prod_congr rfl (fun q _ => Finset.prod_congr rfl (fun r _ => ?_))
  exact congrArg Nat.factorial (Fintype.card_congr (cfOriginalS2RefilledColourFibreEquiv31 F L h u c r q).symm)

#print axioms cfOriginalS2RefilledColour_read31
#print axioms cfOriginalS2RefilledColourFibreEquiv31
#print axioms cfOriginalS2RefilledOccurrences_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

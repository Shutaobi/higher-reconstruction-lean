import HigherReconstruction.HRMarkedCFActualArcOrderedValues31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledColour31

/-! The actual row enumeration of the original parent carries its
colours across reattachment without changing source/colour sites.
Thus the original source-derivative stock is the same for each choice. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1500000

variable {I : Type}

def cfOriginalS2RefilledColouredOrder31 (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    List (CFActualColouredArc31 b m I) :=
  List.ofFn fun i => (((cfOriginalS2RefilledArcs31 F L h u) (ord i)).val,c (ord i))

theorem cfOriginalS2RefilledColouredOrder_literal31 (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    cfOriginalS2RefilledColouredOrder31 F L h ord u c =
      List.ofFn (fun i =>
        let a := (cfOriginalS2RefilledArcs31 F L h u) (ord i)
        (a.val,cfOriginalS2RefilledColour31 F L h u c a)) := by
  apply congrArg List.ofFn
  funext i
  exact Prod.ext rfl (cfOriginalS2RefilledColour_read31 F L h u c (ord i)).symm

def cfOriginalS2LiteralSites31 (ord : Fin G.arcs.card ≃ ↥G.arcs) (c : ↥G.arcs → Option I) :
    List (Axis b I) := List.ofFn fun i => ((ord i).val.1,c (ord i))

theorem cfOriginalS2RefilledColouredOrder_site31 (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    ((cfOriginalS2RefilledColouredOrder31 F L h ord u c).map (fun a => (a.1.1,a.2))) =
      cfOriginalS2LiteralSites31 ord c := by
  rw [cfOriginalS2RefilledColouredOrder31,List.map_ofFn,cfOriginalS2LiteralSites31]
  apply congrArg List.ofFn
  funext i
  exact Prod.ext (cfOriginalS2RefilledArcs_source31 F L h u (ord i)) rfl

def cfOriginalS2ParentSiteCount31 (c : ↥G.arcs → Option I) (q : Fin (b+1)) (r : Option I) : ℕ :=
  (Finset.univ.filter (fun a : ↥G.arcs => a.val.1=q ∧ c a=r)).card

theorem cfOriginalS2ParentSiteCount_actualCard31 (c : ↥G.arcs → Option I)
    (q : Fin (b+1)) (r : Option I) :
    cfOriginalS2ParentSiteCount31 c q r = Fintype.card (CFOriginalS2ParentColourFibre31 c r q) := by
  rw [cfOriginalS2ParentSiteCount31,Fintype.card_subtype]

#print axioms cfOriginalS2RefilledColouredOrder_literal31
#print axioms cfOriginalS2RefilledColouredOrder_site31
#print axioms cfOriginalS2ParentSiteCount_actualCard31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

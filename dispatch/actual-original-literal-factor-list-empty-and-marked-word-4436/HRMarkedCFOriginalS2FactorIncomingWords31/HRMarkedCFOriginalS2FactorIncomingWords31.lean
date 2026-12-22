import HigherReconstruction.HRMarkedCFOriginalS2RefilledEndpoints31
import HigherReconstruction.HRMarkedCFActualFactorSlots31
import HigherReconstruction.HRMarkedCFActualArcIncomingAppend31

/-! Build the two literal coloured words of the same reattached parent
in their genuine factor slot orders. Their componentwise target subsequences
are exactly the original factor incoming subsequences at retained vertices. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1600000

theorem cfActualParentDecideIff31 {p q : Prop} [Decidable p] [Decidable q]
    (e : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · have hq : q := e.mp hp
    simp [hp,hq]
  · have hq : ¬ q := fun h => hp (e.mpr h)
    simp [hp,hq]

def cfOriginalS2InnerParentColouredWord31
    (c : CFOriginalS2InnerAxis31 F L h → Option I) : List (CFActualColouredArc31 b m I) :=
  (cfActualFactorSlots31 (cfActualInnerFactor31 F L h).factor).map
    (fun i => (((cfRealActualAxes31 F L h) (.inl i)).val,c i))

def cfOriginalS2OuterParentColouredWord31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : CFOriginalS2OutsideAxis31 F L h → Option I) : List (CFActualColouredArc31 b m I) :=
  (cfActualFactorSlots31 (cfActualOutsideFactor31 F L h).factor).map
    (fun i => (cfOriginalS2RefillOutsideArc31 F L h i (u i),c i))

theorem cfOriginalS2InnerIncoming_inside31 (c : CFOriginalS2InnerAxis31 F L h → Option I)
    (v : CFOriginalS2InnerVertex31 F) :
    cfActualArcIncomingColours31 (cfOriginalS2InnerParentColouredWord31 F L h c)
      ((cfOriginalS2InnerVertexEquiv31 F L) v).val =
        cfActualFactorColourList31 (cfActualInnerFactor31 F L h).factor c v := by
  let S := (cfActualInnerFactor31 F L h).factor
  let u := ((cfOriginalS2InnerVertexEquiv31 F L) v).val
  have eq : (fun i : S.Axis => decide (((cfRealActualAxes31 F L h) (.inl i)).val.2 = u)) =
      (fun i : S.Axis => decide ((S.edge i).2 = v)) := by
    funext i
    exact cfActualParentDecideIff31 (cfOriginalS2InnerTarget_eq31 F L h i v)
  rw [cfActualArcIncomingColours31,cfOriginalS2InnerParentColouredWord31,List.filter_map,List.map_map]
  change ((cfActualFactorSlots31 S).filter (fun i => decide (((cfRealActualAxes31 F L h) (.inl i)).val.2 = u))).map c = _
  rw [eq,cfActualFactorSlots_filter31,cfActualFactorColourList31]

theorem cfOriginalS2InnerIncoming_outside31 (c : CFOriginalS2InnerAxis31 F L h → Option I)
    (v : CFOriginalS2OutsideVertex31 F) :
    cfActualArcIncomingColours31 (cfOriginalS2InnerParentColouredWord31 F L h c) v.val = [] := by
  let S := (cfActualInnerFactor31 F L h).factor
  have eq : (fun i : S.Axis => decide (((cfRealActualAxes31 F L h) (.inl i)).val.2 = v.val)) =
      (fun _ : S.Axis => false) := by
    funext i
    have hn : ((cfRealActualAxes31 F L h) (.inl i)).val.2 ≠ v.val :=
      fun e => v.property (e ▸ (cfRealActualAxis_inside31 F L h i).2)
    exact decide_eq_false hn
  rw [cfActualArcIncomingColours31,cfOriginalS2InnerParentColouredWord31,List.filter_map,List.map_map]
  change ((cfActualFactorSlots31 S).filter (fun i => decide (((cfRealActualAxes31 F L h) (.inl i)).val.2 = v.val))).map c = []
  rw [eq]
  simp

theorem cfOriginalS2OuterIncoming_survivor31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : CFOriginalS2OutsideAxis31 F L h → Option I) (v : CFOriginalS2OutsideVertex31 F) :
    cfActualArcIncomingColours31 (cfOriginalS2OuterParentColouredWord31 F L h u c) v.val =
      cfActualFactorColourList31 (cfActualOutsideFactor31 F L h).factor c
        ((cfOriginalS2OuterVertexEquiv31 F L).symm (some v)) := by
  let T := (cfActualOutsideFactor31 F L h).factor
  let w := (cfOriginalS2OuterVertexEquiv31 F L).symm (some v)
  have eq : (fun i : T.Axis => decide ((cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val)) =
      (fun i : T.Axis => decide ((T.edge i).2 = w)) := by
    funext i
    exact cfActualParentDecideIff31 (cfOriginalS2OuterRefillTarget_survivor31 F L h u i v)
  rw [cfActualArcIncomingColours31,cfOriginalS2OuterParentColouredWord31,List.filter_map,List.map_map]
  change ((cfActualFactorSlots31 T).filter (fun i => decide ((cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val))).map c = _
  rw [eq,cfActualFactorSlots_filter31,cfActualFactorColourList31]

#print axioms cfActualParentDecideIff31
#print axioms cfOriginalS2InnerIncoming_inside31
#print axioms cfOriginalS2InnerIncoming_outside31
#print axioms cfOriginalS2OuterIncoming_survivor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

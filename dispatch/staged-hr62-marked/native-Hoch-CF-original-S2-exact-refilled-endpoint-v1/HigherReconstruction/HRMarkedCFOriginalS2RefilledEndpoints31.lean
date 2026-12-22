import HigherReconstruction.HRMarkedCFOriginalS2VertexPartition31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledArcs31
import HigherReconstruction.HRMarkedCFOriginalS2ColourSplit31

/-! Literal identity of endpoints on each actual S2 factor. On the
inside, the original endpoint is exactly the inner-labelled vertex.
On the outside, the moved endpoint contracts to the actual outer
factor vertex; unmarked endpoints are forced by that equality. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

theorem cfOriginalS2InnerTarget_read31 (i : CFOriginalS2InnerAxis31 F L h) :
    ((cfRealActualAxes31 F L h) (.inl i)).val.2 =
      ((cfOriginalS2InnerVertexEquiv31 F L)
        ((cfActualInnerFactor31 F L h).factor.edge i).2).val := by
  rw [cfRealFactorAxis_inner31 F L h i]
  let a := (cfActualInnerFactor31 F L h).factor.edge i
  change (L.innerArc a).2 = ((cfOriginalS2InnerVertexEquiv31 F L) a.2).val
  rcases a with ⟨q,v⟩
  cases v <;> rfl

theorem cfOriginalS2InnerTarget_eq31 (i : CFOriginalS2InnerAxis31 F L h)
    (v : CFOriginalS2InnerVertex31 F) :
    ((cfRealActualAxes31 F L h) (.inl i)).val.2 =
      ((cfOriginalS2InnerVertexEquiv31 F L) v).val ↔
      ((cfActualInnerFactor31 F L h).factor.edge i).2 = v := by
  rw [cfOriginalS2InnerTarget_read31 F L h i]
  exact ⟨fun e => (cfOriginalS2InnerVertexEquiv31 F L).injective (Subtype.ext e),
    fun e => congrArg (fun w => ((cfOriginalS2InnerVertexEquiv31 F L) w).val) e⟩

theorem cfOriginalS2OuterRefillTarget_contract31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) :
    cfOriginalS2CollapseTarget31 F (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 =
      ((cfOriginalS2OuterVertexEquiv31 F L)
        ((cfActualOutsideFactor31 F L h).factor.edge i).2).map Subtype.val := by
  have hc := congrArg (fun a : Fin (b+1) × Option (Vertex b m) => a.2)
    (cfOriginalS2RefillOutsideArc_contract31 F L h i (u i))
  let a := (cfActualOutsideFactor31 F L h).factor.edge i
  exact hc.trans (cfOriginalS2OuterVertex_arc31 F L a.1 a.2).symm

theorem cfOriginalS2OuterRefillTarget_marked31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) :
    inside F.aerials F.grounds (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 ↔
      ((cfActualOutsideFactor31 F L h).factor.edge i).2 = .inr (cfOriginalS2MarkedGround31 F L) := by
  have hc := congrArg (fun a : Fin (b+1) × Option (Vertex b m) => a.2)
    (cfOriginalS2RefillOutsideArc_contract31 F L h i (u i))
  exact (cfOriginalS2CollapseTarget_none31 F _).symm.trans
    ((congrArg (fun z : Option (Vertex b m) => z=none) hc).to_iff.trans
      (cfOriginalS2OutsideTarget_none_iff31 F L h i))

theorem cfOriginalS2OuterRefillTarget_survivor31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (v : CFOriginalS2OutsideVertex31 F) :
    (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val ↔
      ((cfActualOutsideFactor31 F L h).factor.edge i).2 =
        (cfOriginalS2OuterVertexEquiv31 F L).symm (some v) := by
  let e := cfOriginalS2OuterVertexEquiv31 F L
  let q := ((cfActualOutsideFactor31 F L h).factor.edge i).2
  let w := (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2
  have hh : cfOriginalS2CollapseTarget31 F w = (e q).map Subtype.val :=
    cfOriginalS2OuterRefillTarget_contract31 F L h u i
  constructor
  · intro he
    have hs : (e q).map Subtype.val = some v.val :=
      hh.symm.trans ((cfOriginalS2CollapseTarget_some31 F w v.val).mpr ⟨he,v.property⟩)
    apply e.injective
    rw [e.apply_symm_apply]
    cases hx : e q with
    | none => rw [hx] at hs; cases hs
    | some z =>
      rw [hx] at hs
      exact congrArg Option.some (Subtype.ext (Option.some.inj hs))
  · intro he
    have hE : ((e q).map Subtype.val) = some v.val :=
      congrArg (fun j => (e j).map Subtype.val) he |>.trans
        (congrArg (fun z : Option (CFOriginalS2OutsideVertex31 F) => z.map Subtype.val)
          (e.apply_symm_apply (some v)))
    exact ((cfOriginalS2CollapseTarget_some31 F w v.val).mp (hh.trans hE)).1

#print axioms cfOriginalS2InnerTarget_read31
#print axioms cfOriginalS2InnerTarget_eq31
#print axioms cfOriginalS2OuterRefillTarget_contract31
#print axioms cfOriginalS2OuterRefillTarget_marked31
#print axioms cfOriginalS2OuterRefillTarget_survivor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

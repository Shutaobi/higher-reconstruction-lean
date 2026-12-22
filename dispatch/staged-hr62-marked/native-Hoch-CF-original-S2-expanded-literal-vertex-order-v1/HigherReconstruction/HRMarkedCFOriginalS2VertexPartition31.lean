import HigherReconstruction.HRMarkedCFOriginalS2ClusterIndex31
import HigherReconstruction.HRMarkedCFOriginalS2MarkedGround31

/-! The actual outer vertices are the surviving original vertices
together with one marked new ground. Both this equivalence and the
inner one use precisely the labels fixed in the original analytic face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

abbrev CFOriginalS2InnerVertex31 := Fin F.aerials.card ⊕ Fin F.grounds.card
abbrev CFOriginalS2OuterVertex31 := Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)
abbrev CFOriginalS2OutsideVertex31 := {v : Vertex b m // ¬inside F.aerials F.grounds v}

def cfOriginalS2OuterTo31 : CFOriginalS2OuterVertex31 F → Option (CFOriginalS2OutsideVertex31 F)
  | .inl i => some ⟨.inl (L.oa i).val,(L.oa i).property⟩
  | .inr i => (L.og i).map (fun g => ⟨.inr g.val,g.property⟩)

def cfOriginalS2OuterFrom31 : Option (CFOriginalS2OutsideVertex31 F) → CFOriginalS2OuterVertex31 F
  | none => .inr (cfOriginalS2MarkedGround31 F L)
  | some ⟨.inl i,hi⟩ => .inl (L.oa.symm ⟨i,hi⟩)
  | some ⟨.inr i,hi⟩ => .inr (L.og.symm (some ⟨i,hi⟩))

def cfOriginalS2OuterVertexEquiv31 :
    CFOriginalS2OuterVertex31 F ≃ Option (CFOriginalS2OutsideVertex31 F) where
  toFun := cfOriginalS2OuterTo31 F L
  invFun := cfOriginalS2OuterFrom31 F L
  left_inv v := by
    cases v with
    | inl i =>
      change Sum.inl (L.oa.symm (L.oa i)) = _
      rw [Equiv.symm_apply_apply]
    | inr i =>
      cases ht : L.og i with
      | none =>
        simp only [cfOriginalS2OuterTo31,ht,Option.map_none,cfOriginalS2OuterFrom31]
        exact congrArg Sum.inr ((congrArg L.og.symm ht).symm.trans (L.og.symm_apply_apply i))
      | some g =>
        simp only [cfOriginalS2OuterTo31,ht,Option.map_some,cfOriginalS2OuterFrom31]
        exact congrArg Sum.inr ((congrArg L.og.symm ht).symm.trans (L.og.symm_apply_apply i))
  right_inv v := by
    cases v with
    | none => simp [cfOriginalS2OuterFrom31,cfOriginalS2OuterTo31,cfOriginalS2MarkedGround_read31]
    | some v =>
      rcases v with ⟨v,hv⟩
      cases v <;> simp [cfOriginalS2OuterFrom31,cfOriginalS2OuterTo31]

def cfOriginalS2InnerVertexEquiv31 :
    CFOriginalS2InnerVertex31 F ≃ {v : Vertex b m // inside F.aerials F.grounds v} :=
  (Equiv.sumCongr L.ia L.ig).trans (cfOriginalS2ClusterLabel31 F)

theorem cfOriginalS2OuterVertex_none31 (v : CFOriginalS2OuterVertex31 F) :
    (cfOriginalS2OuterVertexEquiv31 F L) v = none ↔
      v = .inr (cfOriginalS2MarkedGround31 F L) := by
  let E := cfOriginalS2OuterVertexEquiv31 F L
  change E v = none ↔ v = E.symm none
  exact ⟨fun e => E.injective (e.trans (E.apply_symm_apply none).symm),
    fun e => (congrArg E e).trans (E.apply_symm_apply none)⟩

theorem cfOriginalS2OuterVertex_arc31
    (q : Fin (b+1-F.aerials.card)) (v : CFOriginalS2OuterVertex31 F) :
    ((cfOriginalS2OuterVertexEquiv31 F L) v).map Subtype.val = (L.outerArc (q,v)).2 := by
  cases v with
  | inl i => rfl
  | inr i =>
    change ((L.og i).map (fun a => (⟨Sum.inr a.val,a.property⟩ : CFOriginalS2OutsideVertex31 F))).map Subtype.val =
      (L.og i).map (fun a => Sum.inr a.val)
    cases L.og i <;> rfl

#print axioms cfOriginalS2OuterVertexEquiv31
#print axioms cfOriginalS2InnerVertexEquiv31
#print axioms cfOriginalS2OuterVertex_none31
#print axioms cfOriginalS2OuterVertex_arc31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

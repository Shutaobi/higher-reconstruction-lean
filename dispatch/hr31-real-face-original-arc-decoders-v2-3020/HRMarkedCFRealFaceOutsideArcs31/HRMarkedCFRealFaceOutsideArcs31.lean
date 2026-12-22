import HigherReconstruction.HRMarkedCFRealFaceLabels31
import HigherReconstruction.HRMarkedCFRealFaceArcPartition31

/-! Exact outside edge reconstruction under the actual selected
contraction. No two outside arrows are identified unless the frozen
Clean no-parallel condition permits it, and no new loop is created. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
open Motion.Stokes.Configuration
open FaceCensus
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

def cfDecodeOutsideTarget31 (v : Vertex b m) :
    Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1) :=
  if h : inside F.aerials F.grounds v then
    .inr (L.og.symm none)
  else
    match v with
    | .inl a => .inl (L.oa.symm ⟨a,h⟩)
    | .inr a => .inr (L.og.symm (some ⟨a,h⟩))

theorem cfDecodeOutsideTarget_read31 (v : Vertex b m) :
    Sum.elim (fun i => some (Sum.inl (L.oa i).val : Vertex b m))
      (fun i => (L.og i).map fun j => (Sum.inr j.val : Vertex b m)) (cfDecodeOutsideTarget31 F L v) =
    if inside F.aerials F.grounds v then none else some v := by
  by_cases h : inside F.aerials F.grounds v
  · simp [cfDecodeOutsideTarget31,h]
  · cases v <;> simp [cfDecodeOutsideTarget31,h]

def cfOriginalOutsideArc31 (e : ↥(cfRealFaceOuterArcset31 F)) : ↥G.arcs :=
  ⟨e.val,(Finset.mem_filter.mp e.property).1⟩

def cfDecodeOutsideArc31 (e : ↥(cfRealFaceOuterArcset31 F)) :
    Fin (b+1-F.aerials.card) ×
      (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) :=
  (L.oa.symm ⟨e.val.1,(Finset.mem_filter.mp e.property).2⟩,cfDecodeOutsideTarget31 F L e.val.2)

theorem cfDecodeOutsideArc_read31 (e : ↥(cfRealFaceOuterArcset31 F)) :
    L.outerArc (cfDecodeOutsideArc31 F L e) = F.contracted (cfOriginalOutsideArc31 F e) := by
  apply Prod.ext
  · simp [Labels.outerArc,cfDecodeOutsideArc31,cfOriginalOutsideArc31,RealFace.contracted]
  · exact cfDecodeOutsideTarget_read31 F L e.val.2

theorem cfDecodeOutsideArc_inj31 (clean : F.Clean) : Function.Injective (cfDecodeOutsideArc31 F L) := by
  intro a b h
  have e : F.contracted (cfOriginalOutsideArc31 F a) = F.contracted (cfOriginalOutsideArc31 F b) :=
    (cfDecodeOutsideArc_read31 F L a).symm.trans
      ((congrArg L.outerArc h).trans (cfDecodeOutsideArc_read31 F L b))
  have p : F.parallel (cfOriginalOutsideArc31 F a) (cfOriginalOutsideArc31 F b) :=
    ⟨(Finset.mem_filter.mp a.property).2,(Finset.mem_filter.mp b.property).2,e⟩
  exact Subtype.ext (congrArg (fun z : ↥G.arcs => z.val) (clean.2.2 _ _ p))

theorem cfDecodeOutsideArc_proper31 (e : ↥(cfRealFaceOuterArcset31 F)) :
    (cfDecodeOutsideArc31 F L e).2 ≠ .inl (cfDecodeOutsideArc31 F L e).1 := by
  intro h
  have w : (F.contracted (cfOriginalOutsideArc31 F e)).2 = some (.inl e.val.1) := by
    rw [← cfDecodeOutsideArc_read31 F L e]
    change Sum.elim (fun i => some (Sum.inl (L.oa i).val : Vertex b m))
      (fun i => (L.og i).map fun j => (Sum.inr j.val : Vertex b m))
      (cfDecodeOutsideArc31 F L e).2 = _
    rw [h]
    simp [cfDecodeOutsideArc31]
  change (if inside F.aerials F.grounds e.val.2 then none else some e.val.2) = some (.inl e.val.1) at w
  by_cases p : inside F.aerials F.grounds e.val.2
  · simp [p] at w
  · have he : e.val.2 = .inl e.val.1 := by simpa [p] using w
    exact G.proper e.val (Finset.mem_filter.mp e.property).1 he

#print axioms cfDecodeOutsideArc_read31
#print axioms cfDecodeOutsideArc_inj31
#print axioms cfDecodeOutsideArc_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

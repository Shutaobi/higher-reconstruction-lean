import HigherReconstruction.HRMarkedCFRealFaceLabels31

/-! Exact inner edge reindexing for the original selected Type-(a)
CF graph. It uses no chart integrals or assumptions on factor weights. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
open Motion.Stokes.Configuration
open FaceCensus
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

def cfInsideTarget31 (v : Vertex b m) (h : inside F.aerials F.grounds v) :
    Fin F.aerials.card ⊕ Fin F.grounds.card :=
  match v with
  | .inl i => .inl (L.ia.symm ⟨i,h⟩)
  | .inr j => .inr (L.ig.symm ⟨j,h⟩)

theorem cfInsideTarget_read31 (v : Vertex b m) (h : inside F.aerials F.grounds v) :
    Sum.elim (fun i => Sum.inl (L.ia i).val) (fun j => Sum.inr (L.ig j).val)
      (cfInsideTarget31 F L v h) = v := by
  cases v <;> simp [cfInsideTarget31]

def cfDecodeInnerArc31 (e : ↥F.inner) :
    Fin F.aerials.card × (Fin F.aerials.card ⊕ Fin F.grounds.card) :=
  (L.ia.symm ⟨e.val.1,(Finset.mem_filter.mp e.property).2.1⟩,
    cfInsideTarget31 F L e.val.2 (Finset.mem_filter.mp e.property).2.2)

theorem cfDecodeInnerArc_read31 (e : ↥F.inner) :
    L.innerArc (cfDecodeInnerArc31 F L e) = e.val := by
  apply Prod.ext
  · simp [Labels.innerArc,cfDecodeInnerArc31]
  · exact cfInsideTarget_read31 F L _ _

theorem cfDecodeInnerArc_inj31 : Function.Injective (cfDecodeInnerArc31 F L) := by
  intro a b h
  apply Subtype.ext
  calc
    a.val = L.innerArc (cfDecodeInnerArc31 F L a) := (cfDecodeInnerArc_read31 F L a).symm
    _ = L.innerArc (cfDecodeInnerArc31 F L b) := congrArg L.innerArc h
    _ = b.val := cfDecodeInnerArc_read31 F L b

theorem cfDecodeInnerArc_proper31 (e : ↥F.inner) :
    (cfDecodeInnerArc31 F L e).2 ≠ .inl (cfDecodeInnerArc31 F L e).1 := by
  intro h
  have p : e.val.2 = .inl e.val.1 := by
    rw [← cfDecodeInnerArc_read31 F L e]
    simp [Labels.innerArc,h]
  exact G.proper e.val (Finset.mem_filter.mp e.property).1 p

#print axioms cfDecodeInnerArc_read31
#print axioms cfDecodeInnerArc_inj31
#print axioms cfDecodeInnerArc_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace

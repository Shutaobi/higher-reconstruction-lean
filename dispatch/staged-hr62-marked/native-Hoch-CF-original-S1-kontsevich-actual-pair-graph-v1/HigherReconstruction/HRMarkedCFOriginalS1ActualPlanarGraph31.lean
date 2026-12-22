import HigherReconstruction.HRMarkedCFOriginalS1BoundaryMatrix31
import HigherReconstruction.HRMarkedCFOriginalPlaneUnitSlice31

/-! On the actual S1 count 2r−3 the actual labelled original internal
arcs define the proper-pair list to which Kontsevich §6.6 applies.
The same centred, unit-radius planar shape reads the true original
parent rows for those very arcs, not just a same-sized edge list. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1480000

theorem cfOriginalS1InsideTarget_read31 (v : Vertex b m) (h : inside A ∅ v) :
    v = .inl (cfOriginalS1InsideTarget31 A v h).val := by
  cases v with
  | inl i => rfl
  | inr j => exact (Finset.not_mem_empty j h).elim

def cfOriginalS1ActualInsidePair31 (e : ↥(internal G A ∅)) : ↥A × ↥A :=
  let h := (Finset.mem_filter.mp e.property).2
  (⟨e.val.1,h.1⟩,cfOriginalS1InsideTarget31 A e.val.2 h.2)

theorem cfOriginalS1ActualInsidePair_proper31 (e : ↥(internal G A ∅)) :
    (cfOriginalS1ActualInsidePair31 A G e).1 ≠ (cfOriginalS1ActualInsidePair31 A G e).2 := by
  intro h
  have hmem := Finset.mem_filter.mp e.property
  have hread := cfOriginalS1InsideTarget_read31 A e.val.2 hmem.2.2
  have hh : e.val.1 = (cfOriginalS1InsideTarget31 A e.val.2 hmem.2.2).val :=
    congrArg Subtype.val h
  exact G.proper e.val hmem.1 (hread.trans (congrArg Sum.inl hh.symm))

def cfOriginalS1ActualInsideGraph31 (L : Fin A.card ≃ ↥A)
    (idx : Axes A.card ≃ ↥(internal G A ∅)) : Edges A.card where
  src a := L.symm (cfOriginalS1ActualInsidePair31 A G (idx a)).1
  dst a := L.symm (cfOriginalS1ActualInsidePair31 A G (idx a)).2
  proper a h :=
    cfOriginalS1ActualInsidePair_proper31 A G (idx a) (L.symm.injective h)

theorem cfOriginalS1ActualInsideGraph_read31 (L : Fin A.card ≃ ↥A)
    (idx : Axes A.card ≃ ↥(internal G A ∅)) (x : Fibre K A.card) (v : Fin A.card → K × K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (a : Axes A.card) :
    let E := cfOriginalS1ActualInsideGraph31 A G L idx
    cfOriginalS1BoundaryEdge31 A (fun i => (x.val (L.symm i),v (L.symm i))) Q (idx a).val =
      dArg (x.val (E.dst a)-x.val (E.src a)) (v (E.dst a)-v (E.src a)) := by
  have h : (idx a).val.1 ∈ A ∧ inside A ∅ (idx a).val.2 :=
    (Finset.mem_filter.mp (idx a).property).2
  dsimp only
  rw [cfOriginalS1BoundaryEdge31,dif_pos h,cfOriginalS1InnerRegularized_face31]
  rfl

def cfOriginalS1ActualUnitFrame31 (u v : Fin A.card)
    (direction : CFOriginalPlaneUnitSlice31 K u v → Axes A.card → Fin A.card → K × K) :
    Slice K A.card where
  domain := CFOriginalPlaneUnitSlice31 K u v
  points := Subtype.val
  tangent := direction

theorem cfOriginalS1ActualUnitFrame_parentRows31 (L : Fin A.card ≃ ↥A)
    (idx : Axes A.card ≃ ↥(internal G A ∅)) (u v : Fin A.card)
    (direction : CFOriginalPlaneUnitSlice31 K u v → Axes A.card → Fin A.card → K × K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K)
    (x : CFOriginalPlaneUnitSlice31 K u v) (a j : Axes A.card) :
    rows (cfOriginalS1ActualUnitFrame31 A u v direction) (cfOriginalS1ActualInsideGraph31 A G L idx) x a j =
      cfOriginalS1BoundaryEdge31 A (fun i => (x.val.val (L.symm i),direction x j (L.symm i))) Q (idx a).val :=
  (cfOriginalS1ActualInsideGraph_read31 A G L idx x.val (direction x j) Q a).symm

theorem cfOriginalS1ActualInsideEnumerate31 (h : (internal G A ∅).card = 2*A.card-3) :
    Nonempty (Axes A.card ≃ ↥(internal G A ∅)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin,Fintype.card_coe,h]

#print axioms cfOriginalS1ActualInsidePair_proper31
#print axioms cfOriginalS1ActualInsideGraph_read31
#print axioms cfOriginalS1ActualUnitFrame_parentRows31
#print axioms cfOriginalS1ActualInsideEnumerate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace

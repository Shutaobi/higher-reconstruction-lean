import HigherReconstruction.HRMarkedCFOriginalS1EveryArc31
import HigherReconstruction.DiagonalAngularFaceDegree

/-! Original all-S1 tangent restriction prior to imposing the
2r−3 edge count. The branch at every original arc is the actual
cluster membership, not a choice of rows. No face integral is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1580000

def cfOriginalS1InsideTarget31 (v : Vertex b m) (h : inside A ∅ v) : ↥A :=
  match v with
  | .inl i => ⟨i,h⟩
  | .inr j => False.elim (Finset.not_mem_empty j h)

def cfOriginalS1BoundaryEdge31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (e : Arc b m) : K :=
  if h : e.1 ∈ A ∧ inside A ∅ e.2 then
    cfOriginalS1InnerRegularized31 A 0 0 P Q ⟨e.1,h.1⟩ (cfOriginalS1InsideTarget31 A e.2 h.2)
  else cfOriginalS1RawEdge31 A 0 0 P Q e

theorem cfOriginalS1BoundaryEdge_inner_read31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (i j : ↥A) :
    cfOriginalS1BoundaryEdge31 A P Q (i.val,.inl j.val) =
      dArg ((P j).1-(P i).1) ((P j).2-(P i).2) := by
  have h : (i.val,.inl j.val : Arc b m).1 ∈ A ∧ inside A ∅ (i.val,.inl j.val : Arc b m).2 :=
    ⟨i.property,j.property⟩
  rw [cfOriginalS1BoundaryEdge31,dif_pos h]
  exact cfOriginalS1InnerRegularized_face31 A P Q i j

theorem cfOriginalS1BoundaryEdge_insideZero31 (P : ↥A → K × K)
    (Q : CFOriginalS1OutsideVertex31 A m → CFOriginalS1PointJet31 K) (e : Arc b m)
    (he : e.1 ∈ A ∧ inside A ∅ e.2) :
    cfOriginalS1BoundaryEdge31 A (fun i => (P i,0)) Q e = 0 := by
  rw [cfOriginalS1BoundaryEdge31,dif_pos he,cfOriginalS1InnerRegularized_face31]
  simp [dArg]

theorem cfOriginalS1BoundaryEdge_outsideZero31 (P : ↥A → CFOriginalS1PointJet31 K)
    (Q : CFOriginalS1OutsideVertex31 A m → K × K) (e : Arc b m)
    (he : ¬ (e.1 ∈ A ∧ inside A ∅ e.2)) :
    cfOriginalS1BoundaryEdge31 A P (fun i => (Q i,0)) e = 0 := by
  rw [cfOriginalS1BoundaryEdge31,dif_neg he,cfOriginalS1RawEdge_outer_face31]
  exact cfRealAmbientProp_zero31 _ _

abbrev CFOriginalS1ProductAxes31 {b : ℕ} (A : Finset (Fin (b+1))) (m : ℕ) :=
  Fin (2*A.card-3) ⊕ Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2)

def cfOriginalS1AxisInner31 (c : CFOriginalS1ProductAxes31 A m) : Bool :=
  Sum.elim (fun _ => true) (fun _ => false) c

variable (P : ↥A → K × K) (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dP : Fin (2*A.card-3) → ↥A → K × K)
    (dQ : Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2) → CFOriginalS1OutsideVertex31 A m → K × K)

def cfOriginalS1BoundaryMatrix31 (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m) :
    Matrix G.arcs G.arcs K :=
  Matrix.of fun e c => cfOriginalS1BoundaryEdge31 A
    (fun i => (P i,Sum.elim (fun j => dP j i) (fun _ => 0) (axes c)))
    (fun i => (Q i,Sum.elim (fun _ => 0) (fun j => dQ j i) (axes c))) e.val

theorem cfOriginalS1BoundaryMatrix_separated31 (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m)
    (e c : ↥G.arcs) (h : decide (e.val.1 ∈ A ∧ inside A ∅ e.val.2) ≠ cfOriginalS1AxisInner31 A (axes c)) :
    cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes e c = 0 := by
  change cfOriginalS1BoundaryEdge31 A
    (fun i => (P i,Sum.elim (fun j => dP j i) (fun _ => 0) (axes c)))
    (fun i => (Q i,Sum.elim (fun _ => 0) (fun j => dQ j i) (axes c))) e.val = 0
  cases hc : axes c with
  | inl j =>
    have he : ¬ (e.val.1 ∈ A ∧ inside A ∅ e.val.2) := by
      intro he
      apply h
      rw [hc,decide_eq_true he]
      rfl
    exact cfOriginalS1BoundaryEdge_outsideZero31 A _ Q e.val he
  | inr j =>
    have he : e.val.1 ∈ A ∧ inside A ∅ e.val.2 := by
      by_contra he
      apply h
      rw [hc,decide_eq_false he]
      rfl
    exact cfOriginalS1BoundaryEdge_insideZero31 A P _ e.val he

#print axioms cfOriginalS1BoundaryEdge_inner_read31
#print axioms cfOriginalS1BoundaryEdge_insideZero31
#print axioms cfOriginalS1BoundaryEdge_outsideZero31
#print axioms cfOriginalS1BoundaryMatrix_separated31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace

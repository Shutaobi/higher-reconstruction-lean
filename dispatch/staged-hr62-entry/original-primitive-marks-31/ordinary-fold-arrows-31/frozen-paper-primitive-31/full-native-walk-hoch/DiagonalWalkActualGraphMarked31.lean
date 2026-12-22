import HigherReconstruction.DiagonalWalkActualGraphMap31
import HigherReconstruction.DiagonalGraphSeam

/-! Degree-zero same-mark readback on the literal native graph:
the discrepancy at F(x) is an actual boundary in the actual
target endomorphism complex, not merely an abstract class match. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk Table.Graph DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M)
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 148000

theorem actualWalkGraphLeftHead31 (e : Cycle (glue F) 0) (x : S) :
    ((Cycle.restrict (left_total F) e).jet.z x).val=(e.jet.z (.inl x)).val :=
  Cycle.restrict_eq (left_total F) e (.nil x) rfl

theorem actualWalkGraphRightHead31 (e : Cycle (glue F) 0) (x : T) :
    ((Cycle.restrict (right_total F) e).jet.z x).val=(e.jet.z (.inr x)).val :=
  Cycle.restrict_eq (right_total F) e (.nil x) rfl

theorem actualWalkGraphSeam31 (e : Cycle (glue F) 0) (x : S) :
    F.push x x 0 ((Cycle.restrict (left_total F) e).jet.z x).val -
      ((Cycle.restrict (right_total F) e).jet.z (F.obj x)).val ∈
        boundaries (M.hom (F.obj x) (F.obj x)) 0 := by
  rw [actualWalkGraphLeftHead31,actualWalkGraphRightHead31]
  exact Table.Graph.seam_boundary F e.jet x

theorem actualWalkGraphMap31_markedBoundary
    (q : Function.Bijective (actualWalkPullH31 (right_total F) 0)) (c : Cycle M 0) (x : S) :
    ∃ a : Cycle L 0,
      actualWalkClass31 a=actualWalkGraphMap31 F 0 q (actualWalkClass31 c) ∧
      F.push x x 0 (a.jet.z x).val - (c.jet.z (F.obj x)).val ∈
        boundaries (M.hom (F.obj x) (F.obj x)) 0 := by
  obtain ⟨e,hc,ha⟩ := actualWalkGraphMap31_commonRepresentative F 0 q c
  refine ⟨Cycle.restrict (left_total F) e,ha.symm,?_⟩
  have ht : Cohomologous (Cycle.restrict (right_total F) e) c :=
    (actualWalkClass31_degreeZero _ _).mp hc
  have h₁ := actualWalkGraphSeam31 F e x
  have h₂ := ht.head_exact (F.obj x)
  have hsum := (boundaries (M.hom (F.obj x) (F.obj x)) 0).add_mem h₁ h₂
  convert hsum using 1
  abel

#print axioms actualWalkGraphLeftHead31
#print axioms actualWalkGraphRightHead31
#print axioms actualWalkGraphSeam31
#print axioms actualWalkGraphMap31_markedBoundary
end HigherReconstruction.PointRecovery.Morita.Hoch
end

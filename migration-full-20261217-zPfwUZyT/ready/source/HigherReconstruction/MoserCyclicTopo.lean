
import HigherReconstruction.MoserCyclicLimit
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k]

def limitTopology : TopologicalSpace (Limit (k:=k) (X:=X)) :=
  pointTopology (fun x => x.val)

theorem fromLimit_continuous :
    @Continuous _ _ (limitTopology (k:=k) (X:=X)) (piecesTopology (k:=k) (order (X:=X))) fromLimit :=
  point_factor _ _ _ fun n => ⟨n+1,fun y => finiteCyclicEquiv (n+1) y ⟨n,Nat.lt_succ_self n⟩,fun _ => rfl⟩

theorem toLimit_continuous :
    @Continuous _ _ (piecesTopology (k:=k) (order (X:=X))) (limitTopology (k:=k) (X:=X)) toLimit := by
  apply continuous_point (fun x : Limit (k:=k) (X:=X) => x.val)
  intro n
  letI : TopologicalSpace (∀ i : ℕ, Neck (k:=k) (order (X:=X)) i) := piecesTopology order
  letI : ∀ i : Fin n, TopologicalSpace (Neck (k:=k) (order (X:=X)) i.val) := fun _ => ⊥
  letI : ∀ i : Fin n, DiscreteTopology (Neck (k:=k) (order (X:=X)) i.val) := fun _ => discreteTopology_bot _
  letI : TopologicalSpace (CyclicJet k X n) := ⊥
  have h : Continuous (fun x : ∀ i, Neck (k:=k) (order (X:=X)) i => fun i : Fin n => x i.val) :=
    continuous_pi (fun i => point_continuous (fun x : ∀ j, Neck (k:=k) (order (X:=X)) j => x) i.val)
  exact (continuous_of_discreteTopology (f := (finiteCyclicEquiv (k:=k) (X:=X) n).symm)).comp h

def cyclicLimitHomeomorph :
    @Homeomorph (Words (k:=k) (order (X:=X)) ⧸ boundary (k:=k) order) (Limit (k:=k) (X:=X))
      (quotientTopology order) limitTopology := by
  letI : TopologicalSpace (Words (k:=k) (order (X:=X)) ⧸ boundary order) := quotientTopology order
  letI : TopologicalSpace (Limit (k:=k) (X:=X)) := limitTopology
  letI : TopologicalSpace (∀ n, Neck (k:=k) (order (X:=X)) n) := piecesTopology order
  refine ⟨(toCyclicLimit (k:=k) (X:=X)).toEquiv,?_,?_⟩
  · exact toLimit_continuous.comp (quotientPiecesHomeomorph (k:=k) (order (X:=X))).continuous
  · exact (quotientPiecesHomeomorph (k:=k) (order (X:=X))).continuous_invFun.comp fromLimit_continuous

#print axioms cyclicLimitHomeomorph
end HigherReconstruction.Moser.CyclicComplete


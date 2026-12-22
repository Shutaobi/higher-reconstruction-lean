
import HigherReconstruction.GZJetJacobiCanonical
import HigherReconstruction.GZJetMarked
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open Topology
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
variable (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)

def jacobiJet := (h0Jacobi W E rev).symm.trans (h0JetAlg E)

theorem jacobiJet_class (x : ZeroArray k (gamma q)) (n : ℕ) :
    (jacobiJet W E rev ((literalJacobiRelations (q:=q) W).mkQ x)).val n =
      ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
        (JetQuotient.cut pathLength n x) := by
  rw [← h0Jacobi_mk W E rev]
  change (h0JetAlg E ((h0Jacobi W E rev).symm (h0Jacobi W E rev ((boundariesZero E).mkQ x)))).val n = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem jacobiJet_marked (i : I) (n : ℕ) :
    (jacobiJet W E rev ((literalJacobiRelations (q:=q) W).mkQ (chosenVertex i))).val n =
      ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
        (fun p => if p.val.val.start=i ∧ p.val.val.arrows=[] then 1 else 0) := by
  rw [jacobiJet_class]
  apply congrArg ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
  funext p
  change chosenVertex (k:=k) (q:=gamma q) i p.val = _
  rw [chosenVertex_value]
  by_cases h : p.val.val.start=i ∧ p.val.val.arrows=[] <;> simp [h]


def h0JacobiHomeomorph :
    @Homeomorph (hZeroAlgebra E).T (literalJacobi (q:=q) W).T
      (JetQuotient.quotientTopology (boundariesZero E))
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W)) := by
  letI : TopologicalSpace (ZeroArray k (gamma q)) := JetQuotient.sourceTopology k (PathDegree (gamma q) 0)
  letI : TopologicalSpace (HZero E) := JetQuotient.quotientTopology (boundariesZero E)
  letI : TopologicalSpace (ZeroArray k (gamma q) ⧸ literalJacobiRelations W) :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W)
  letI : TopologicalSpace (hZeroAlgebra E).T := JetQuotient.quotientTopology (boundariesZero E)
  letI : TopologicalSpace (literalJacobi (q:=q) W).T :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W)
  change @Homeomorph (HZero E) (ZeroArray k (gamma q) ⧸ literalJacobiRelations W)
    (JetQuotient.quotientTopology (boundariesZero E))
    (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W))
  refine @Homeomorph.mk (HZero E) (ZeroArray k (gamma q) ⧸ literalJacobiRelations W)
    (JetQuotient.quotientTopology (boundariesZero E))
    (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W))
    (h0Jacobi W E rev).toEquiv ?_ ?_
  · change Continuous (h0Jacobi W E rev : HZero E → (ZeroArray k (gamma q) ⧸ literalJacobiRelations W))
    apply (JetQuotient.mkQ_quotient (boundariesZero E)).continuous_iff.mpr
    have h : h0Jacobi W E rev ∘ (boundariesZero E).mkQ =
        (literalJacobiRelations (q:=q) W).mkQ := funext (h0Jacobi_mk W E rev)
    rw [h]
    exact (JetQuotient.mkQ_quotient (literalJacobiRelations (q:=q) W)).continuous
  · change Continuous ((h0Jacobi W E rev).symm : (ZeroArray k (gamma q) ⧸ literalJacobiRelations W) → HZero E)
    apply (JetQuotient.mkQ_quotient (literalJacobiRelations (q:=q) W)).continuous_iff.mpr
    have h : (h0Jacobi W E rev).symm ∘ (literalJacobiRelations (q:=q) W).mkQ =
        (boundariesZero E).mkQ := by
      funext x
      change (h0Jacobi W E rev).symm ((literalJacobiRelations (q:=q) W).mkQ x) = _
      rw [← h0Jacobi_mk W E rev,AlgEquiv.symm_apply_apply]
    rw [h]
    exact (JetQuotient.mkQ_quotient (boundariesZero E)).continuous

variable [Fintype I] [Fintype J]

def jacobiJetHomeomorph :
    @Homeomorph (literalJacobi (q:=q) W).T (JetQuotient.Limit pathLength (boundariesZero E))
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W))
      (JetQuotient.limitTopology pathLength (boundariesZero E)) :=
  @Homeomorph.trans _ _ _ (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W))
    (JetQuotient.quotientTopology (boundariesZero E))
    (JetQuotient.limitTopology pathLength (boundariesZero E))
    (@Homeomorph.symm _ _ (JetQuotient.quotientTopology (boundariesZero E))
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W)) (h0JacobiHomeomorph W E rev))
    (h0JetHomeomorph E)

theorem jacobiJet_maps_agree :
    (@Homeomorph.toEquiv _ _ (JetQuotient.quotientTopology (literalJacobiRelations (q:=q) W))
      (JetQuotient.limitTopology pathLength (boundariesZero E)) (jacobiJetHomeomorph W E rev)) =
      (jacobiJet W E rev).toEquiv := rfl

#print axioms jacobiJetHomeomorph
#print axioms jacobiJet_maps_agree
#print axioms jacobiJet_class
#print axioms jacobiJet_marked
end HigherReconstruction.PCDual.GZ.Literal


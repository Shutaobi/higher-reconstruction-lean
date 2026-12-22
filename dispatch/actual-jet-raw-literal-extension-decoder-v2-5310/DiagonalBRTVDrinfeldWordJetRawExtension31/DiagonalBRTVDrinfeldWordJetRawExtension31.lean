import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawStrictSource31
import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawEpsilon31

/-! The actual quotient extends into the actual separating jet target.
The specified epsilon is sent to a true contraction, whose first
coordinate is exactly literal raw epsilon prefix. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
open DrinfeldWordJet31

def jetRawEpsilonJet31 (A B : X) (h : Acy B) :
    ((jetTargetTable31 (jetRawFibres31 L Acy A)).hom B B).X (-1) :=
  ((fun _ _ e => jetRawEpsilonWord31 L A B e.down h),jetGradId31 (jetRawFibres31 L Acy A B))

theorem jetRawEpsilonJet_d31 (A B : X) (h : Acy B) :
    ((jetTargetTable31 (jetRawFibres31 L Acy A)).hom B B).d (-1)
      (jetRawEpsilonJet31 (L:=L) A B h) = (jetTargetTable31 (jetRawFibres31 L Acy A)).id B :=
  rfl

variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

def jetRawExtension31 (A : X) :
    ExactDrinfeldStrictExtension31 Q.ingress (jetRawSourceFunctor31 A) Q.epsilon
      (jetRawEpsilonJet31 A) :=
  Q.extend (jetTargetTable31 (jetRawFibres31 L Acy A)) (fun B : X => B)
    (jetRawSourceFunctor31 A) (jetRawEpsilonJet31 A) (jetRawEpsilonJet_d31 A)

#print axioms jetRawEpsilonJet31
#print axioms jetRawEpsilonJet_d31
#print axioms jetRawExtension31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end

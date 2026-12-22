import HigherReconstruction.MoserFormalChart

/-! Actual augmented derivations descend to the literal cyclic
quotient and formal right flow commutes with cyclic projection. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow
variable {k X : Type*} [Field k] {n : ℕ}

namespace AugJetDerivation

theorem map_comm (D : AugJetDerivation k X n) (a b : JetVec k X n) :
    D.toLin (jetComm a b) = jetComm (D.toLin a) b + jetComm a (D.toLin b) := by
  rw [jetComm, map_sub, D.leibniz, D.leibniz]
  unfold jetComm
  abel

theorem preserves_comms (D : AugJetDerivation k X n) :
    trueJetComms k X n ≤ (trueJetComms k X n).comap D.toLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  change D.toLin (jetComm a b) ∈ trueJetComms k X n
  rw [D.map_comm]
  exact Submodule.add_mem _ (jetComm_mem _ _) (jetComm_mem _ _)

def toCyclic (D : AugJetDerivation k X n) : Module.End k (CyclicJet k X n) :=
  (trueJetComms k X n).mapQ (trueJetComms k X n) D.toLin D.preserves_comms

@[simp] theorem toCyclic_proj (D : AugJetDerivation k X n) (p : JetVec k X n) :
    D.toCyclic (cyclicProj k X n p) = cyclicProj k X n (D.toLin p) := rfl

end AugJetDerivation

variable [CharZero k]

omit [CharZero k] in
theorem backward_proj (D : ℕ → AugJetDerivation k X n) :
    ∀ r (p : JetVec k X n),
      cyclicProj k X n (backward (fun s => (D s).toLin) r p) =
        backward (fun s => (D s).toCyclic) r (cyclicProj k X n p) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => intro p; simp [backward]
    | succ r =>
      intro p
      unfold backward
      rw [solution_succ,solution_succ]
      unfold convolution rightOperator
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply, map_smul,
        map_sum, LinearMap.flip_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      let a : Module.End k (JetVec k X n) := backward (fun l => (D l).toLin) j.val
      let b : Module.End k (CyclicJet k X n) := backward (fun l => (D l).toCyclic) j.val
      let d := D (r-j.val)
      change cyclicProj k X n (-(a (d.toLin p))) = -(b (d.toCyclic (cyclicProj k X n p)))
      rw [map_neg, AugJetDerivation.toCyclic_proj]
      exact congrArg (fun z : CyclicJet k X n => -z) (ih j j.isLt (d.toLin p))

#print axioms AugJetDerivation.toCyclic
#print axioms backward_proj

end HigherReconstruction.Moser.InverseLimit

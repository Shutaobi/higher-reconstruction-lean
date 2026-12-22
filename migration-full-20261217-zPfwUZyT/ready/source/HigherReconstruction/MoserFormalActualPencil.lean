import HigherReconstruction.MoserFormalPencilCoeff

/-! Identify the actual finite cyclic tangent and actual pencil
coefficients used by the power-series chart. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset Finset.Nat Matrix
open HigherReconstruction.Moser.FormalFlow
open scoped Matrix

variable {k X : Type*} [Field k] {n : ℕ}

theorem polyJet_cutPotential (n : ℕ) (P : WordSeries k X) :
    polyJetLin k X n (cutPotential n P) = trunc n P := by
  rw [cutPotential, polyJetLin_apply, ← polyJet_rest (Nat.le_succ n), polyJet_flat, rest_trunc]

theorem tangent_cyclic (D : AugJetDerivation k X n) (P : WordSeries k X) :
    tangentValue D P = D.toCyclic (cyclicCut n P) := by
  rw [tangentValue, cyclicCut, AugJetDerivation.toCyclic_proj, polyJet_cutPotential]

theorem log_velocity (W V : WordSeries k X) :
    jetLog n (velocity W V) = cyclicCut n V - cyclicCut n W := by
  let A : JetVec k X n := trunc n W
  let B : JetVec k X n := trunc n V
  have e : trunc n (velocity W V) = B - A := rfl
  change cyclicProj k X n (trunc n (velocity W V)) =
    cyclicProj k X n B - cyclicProj k X n A
  rw [e, map_sub]

theorem completedPencil_log (W V : WordSeries k X) (t : k) :
    cyclicCut n (completedPencil W V t) = jetPencil W V n t := by
  let A : JetVec k X n := trunc n W
  let B : JetVec k X n := trunc n V
  have e : trunc n (completedPencil W V t) = (1-t) • A + t • B := rfl
  change cyclicProj k X n (trunc n (completedPencil W V t)) =
    (1-t) • cyclicProj k X n A + t • cyclicProj k X n B
  rw [e,map_add,map_smul,map_smul]

def affineCoeffs {E : Type*} [AddCommGroup E] (p v : E) (n : ℕ) : E :=
  if n = 0 then p else if n = 1 then v else 0

theorem deriv_affine {E : Type*} [AddCommGroup E] [Module k E] (p v : E) :
    HigherReconstruction.Moser.FormalFlow.deriv (k:=k) (affineCoeffs p v) = HigherReconstruction.Moser.FormalFlow.constant v := by
  funext r
  cases r with
  | zero => simp [HigherReconstruction.Moser.FormalFlow.deriv,affineCoeffs,HigherReconstruction.Moser.FormalFlow.constant]
  | succ r => simp [HigherReconstruction.Moser.FormalFlow.deriv,affineCoeffs,HigherReconstruction.Moser.FormalFlow.constant]

theorem action_affine_zero {E : Type*} [AddCommGroup E] [Module k E]
    (D : ℕ → Module.End k E) (p v : E) :
    binConv evalPair D (affineCoeffs p v) 0 = D 0 p := by
  simp [binConv,evalPair,affineCoeffs]

theorem action_affine_succ {E : Type*} [AddCommGroup E] [Module k E]
    (D : ℕ → Module.End k E) (p v : E) (r : ℕ) :
    binConv evalPair D (affineCoeffs p v) (r+1) = D (r+1) p + D r v := by
  unfold binConv
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [evalPair, LinearMap.id_coe, id_eq, affineCoeffs, Nat.succ_ne_zero, if_false]
  cases r with
  | zero => simp
  | succ r =>
    congr 1
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.zero_add, show ∀ x : ℕ, x+1+1 ≠ 1 by omega,
      if_false, map_zero, Finset.sum_const_zero, add_zero, if_true]

#print axioms tangent_cyclic
#print axioms action_affine_succ

end HigherReconstruction.Moser.InverseLimit

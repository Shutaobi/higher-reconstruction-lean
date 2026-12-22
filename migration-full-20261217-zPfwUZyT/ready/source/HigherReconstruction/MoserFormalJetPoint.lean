import HigherReconstruction.MoserFormalJetVelocity
import HigherReconstruction.MoserFormalLinear

/-! Formal transporter linear equations for the literal quotient projection.
Jet and cyclic matrices are formed from the same augmented derivations. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Moser.Pencil
open scoped Matrix PowerSeries

variable {k X i o j c : Type*} [Field k] {n : ℕ}

theorem proj_matrix_intertwine [Fintype j] [DecidableEq j] [Fintype c] [DecidableEq c]
    (b : Module.Basis j k (JetVec k X n)) (d : Module.Basis c k (CyclicJet k X n))
    (D : ℕ → AugJetDerivation k X n) :
    (LinearMap.toMatrix b d (cyclicProj k X n)).map PowerSeries.C *
      matSeries b (backward (fun r => (D r).toLin)) =
    matSeries d (backward (fun r => (D r).toCyclic)) *
      (LinearMap.toMatrix b d (cyclicProj k X n)).map PowerSeries.C := by
  apply Matrix.ext
  intro p q
  have e : (fun l => cyclicProj k X n (runAt (backward (fun r => (D r).toLin)) (b q) l)) =
      runAt (backward (fun r => (D r).toCyclic)) (cyclicProj k X n (b q)) :=
    funext fun l => backward_proj D l (b q)
  have eq := congrArg (vecSeries d) e
  rw [vecSeries_map b d (cyclicProj k X n), ← matSeries_col b] at eq
  have rhs := vecSeries_eval d (backward (fun r => (D r).toCyclic))
    (constant (cyclicProj k X n (b q)))
  have cst (v : CyclicJet k X n) (G : ℕ → Module.End k (CyclicJet k X n)) :
      binConv evalPair G (constant v) = runAt G v := by
    funext r
    unfold binConv
    have hmem : (r, 0) ∈ antidiagonal r := by simp
    rw [Finset.sum_eq_single_of_mem (r, 0) hmem]
    · simp [constant, evalPair, runAt]
    · intro a ha hne
      have hz : a.2 ≠ 0 := by
        intro h
        apply hne
        rw [mem_antidiagonal, h, add_zero] at ha
        exact Prod.ext ha h
      simp [constant, evalPair, hz]
  rw [cst, vecSeries_constant] at rhs
  rw [rhs] at eq
  have ep := congrFun eq p
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    LinearMap.toMatrix_apply] using ep

variable [CharZero k] [Fintype X] [DecidableEq X]
  [Fintype i] [Fintype o] [DecidableEq o] [Fintype c] [DecidableEq c]

theorem actual_pencil_matrix_eq (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (b : Module.Basis o k (TangentTarget W n))
    (d : Module.Basis c k (CyclicJet k X n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k)
    (good : (((1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1)*C₀).det ≠ 0) :
    let v : TangentTarget W n := chosenVelocity W V mem
    let Q := fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t v s)
    matSeries d (backward (fun s => (Q s).toCyclic)) *ᵥ
      (fun p => PowerSeries.C (d.repr (jetPencil W V n t) p) +
        PowerSeries.X * PowerSeries.C (d.repr v.val p)) =
      (fun p => PowerSeries.C (d.repr (jetPencil W V n t) p)) := by
  dsimp only
  have h := congrArg (vecSeries d) (actual_formal_transport W V eq mem b D C₀ t good)
  rw [vecSeries_eval, vecSeries_constant] at h
  change matSeries d _ *ᵥ vecSeries d
    (fun s => if s = 0 then jetPencil W V n t else if s = 1 then (chosenVelocity W V mem).val else 0) = _ at h
  rwa [vector_affineCoeffs] at h

#print axioms proj_matrix_intertwine
#print axioms actual_pencil_matrix_eq
end HigherReconstruction.Moser.InverseLimit

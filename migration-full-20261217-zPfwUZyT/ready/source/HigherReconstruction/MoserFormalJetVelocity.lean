import HigherReconstruction.MoserFormalActualPencil

/-! Apply the actual formal chart to the actual cyclic pencil. Each
coefficient is a concrete augmented derivation. The curve in the
literal cyclic quotient solves the exact coefficient differential
equation, not a matrix-surjectivity surrogate. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Moser.Pencil
open scoped Matrix

variable {k X o i : Type*} [Field k] [Fintype X] [DecidableEq X]
  [Fintype o] [DecidableEq o] [Fintype i] {n : ℕ}

omit [Fintype i] in
theorem chartMatrix_at (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (t : k) :
    chartMatrix W V eq b D t =
      (1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1 := by
  rw [← affine_at, chartMatrix_affine]

def chosenVelocity (W V : WordSeries k X)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val)) :
    TangentTarget W n :=
  ⟨cyclicCut n V - cyclicCut n W, log_velocity W V ▸ pencil_velocity_image n W V mem⟩

def actualFormalChart (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k)
    (v : TangentTarget W n) : ℕ → i → k :=
  chartCoeffs (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1) C₀ t (b.equivFun v)

theorem formal_tangent_zero (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k) (v : TangentTarget W n)
    (good : (((1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1)*C₀).det ≠ 0) :
    pencilTangent W V eq t (sumDeriv D (actualFormalChart W V eq b D C₀ t v 0)) = v := by
  apply b.equivFun.injective
  rw [← chartMatrix_evaluate, chartMatrix_at W V eq b D t]
  exact chart_vel_zero _ _ _ _ _ good

theorem formal_tangent_succ (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k) (v : TangentTarget W n)
    (good : (((1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1)*C₀).det ≠ 0)
    (r : ℕ) :
    let Q := fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t v s)
    pencilTangent W V eq t (Q (r+1)) +
      (pencilTangent W V eq 1 (Q r) - pencilTangent W V eq 0 (Q r)) = 0 := by
  dsimp only
  apply b.equivFun.injective
  rw [map_add,map_sub,map_zero, ← chartMatrix_evaluate, ← chartMatrix_evaluate,
    ← chartMatrix_evaluate, ← Matrix.sub_mulVec, chartMatrix_at W V eq b D t]
  exact chart_vel_succ _ _ _ _ _ good r

theorem tangentCyclicValue (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (t : k) (D : AugJetDerivation k X n) :
    (pencilTangent W V eq t D).val = D.toCyclic (jetPencil W V n t) := by
  change tangentValue D (completedPencil W V t) = _
  rw [tangent_cyclic, completedPencil_log]

theorem actual_formal_velocity
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k)
    (good : (((1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1)*C₀).det ≠ 0) :
    let v : TangentTarget W n := chosenVelocity W V mem
    let Q := fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t v s)
    let P := affineCoeffs (jetPencil W V n t) v.val
    HigherReconstruction.Moser.FormalFlow.deriv (k:=k) P =
      binConv evalPair (fun s => (Q s).toCyclic) P := by
  let v : TangentTarget W n := chosenVelocity W V mem
  let Q : ℕ → AugJetDerivation k X n := fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t v s)
  change HigherReconstruction.Moser.FormalFlow.deriv (k:=k) (affineCoeffs (jetPencil W V n t) v.val) =
    binConv evalPair (fun s => (Q s).toCyclic) (affineCoeffs (jetPencil W V n t) v.val)
  rw [deriv_affine]
  funext s
  cases s with
  | zero =>
    rw [action_affine_zero]
    change v.val = _
    rw [← tangentCyclicValue W V eq t]
    exact congrArg Subtype.val (formal_tangent_zero W V eq b D C₀ t v good).symm
  | succ s =>
    rw [action_affine_succ]
    change (if s+1 = 0 then v.val else 0) = _
    rw [if_neg (Nat.succ_ne_zero s)]
    have hs := congrArg Subtype.val (formal_tangent_succ W V eq b D C₀ t v good s)
    change (pencilTangent W V eq t (Q (s+1))).val +
      ((pencilTangent W V eq 1 (Q s)).val - (pencilTangent W V eq 0 (Q s)).val) = 0 at hs
    rw [tangentCyclicValue,tangentCyclicValue,tangentCyclicValue,
      jetPencil_one,jetPencil_zero,← map_sub] at hs
    exact hs.symm

theorem actual_formal_transport [CharZero k]
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (b : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (C₀ : Matrix i o k) (t : k)
    (good : (((1-t) • chartMatrix W V eq b D 0 + t • chartMatrix W V eq b D 1)*C₀).det ≠ 0) :
    let v : TangentTarget W n := chosenVelocity W V mem
    let Q := fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t v s)
    let P := affineCoeffs (jetPencil W V n t) v.val
    binConv evalPair (backward (fun s => (Q s).toCyclic)) P =
      HigherReconstruction.Moser.FormalFlow.constant (jetPencil W V n t) := by
  dsimp only
  let Q : ℕ → AugJetDerivation k X n :=
    fun s => sumDeriv D (actualFormalChart W V eq b D C₀ t (chosenVelocity W V mem) s)
  let P : ℕ → CyclicJet k X n := affineCoeffs (jetPencil W V n t) (chosenVelocity W V mem).val
  have h := transport_invariant (fun i => (Q i).toCyclic) P (actual_formal_velocity W V eq mem b D C₀ t good)
  simpa only [P,affineCoeffs,if_pos rfl] using h

#print axioms actual_formal_transport

#print axioms formal_tangent_zero
#print axioms actual_formal_velocity

end HigherReconstruction.Moser.InverseLimit

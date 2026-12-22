import HigherReconstruction.MoserTransportRational

/-! The finite jet transport and formal cyclic right equivalence with no
analytic ODE input. Only the named algebraic open-image theorem and
radical-vanishing theorem enter from outside the development. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix Finset Set MvPolynomial
open HigherReconstruction.Moser.MatrixSystem
open HigherReconstruction.Moser.Pencil
open HigherReconstruction.Moser.AffineZariski
open scoped Matrix PowerSeries

variable {k : Type*} {X : Type} [Field k] [CharZero k] [Fintype X] [DecidableEq X]

def AffineNullstellensatz (k : Type*) [Field k] : Prop :=
  ∀ (I : Type) [Finite I], RadicalVanishing k I

theorem formal_jet_parameters (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {n : ℕ} {o i : Type} [Fintype o] [DecidableEq o] [Fintype i]
    (e : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n)
    (t : k) (hor : Function.Surjective (fun c => chartMatrix W V eq e D t *ᵥ c)) :
    {s : k | ¬ ∃ g : JetAut k X n, g • jetPencil W V n s = jetPencil W V n t}.Finite := by
  let b := Module.finBasis k (JetVec k X n)
  let d := Module.finBasis k (CyclicJet k X n)
  let R := transportDatum b d W V t
  obtain ⟨B, hB⟩ := rightInverse_of_surj _ hor
  have good : (((1-t) • chartMatrix W V eq e D 0 + t • chartMatrix W V eq e D 1)*B).det ≠ 0 := by
    rw [← chartMatrix_at W V eq e D t, hB, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨z,hz,hp⟩ := formal_transport_point W V eq mem b d e D B t good
  have h := formal_parameter_cofinite ch (nul _) (equations R) (MvPolynomial.X (.inl PUnit.unit))
     z t hz (by rw [MvPolynomial.aeval_X,hp])
  apply h.subset
  intro s hs he
  obtain ⟨a, ha, hEq⟩ := he
  obtain ⟨g, hg⟩ := actual_transport_of_point b d W V t a ha
  rw [MvPolynomial.eval_X] at hEq
  exact hs ⟨g, by simpa only [Param, hEq] using hg⟩

theorem jetTransport_from_formal_point (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (n : ℕ) : Nonempty (TransportAt W V n) := by
  haveI := finite_tangent W n
  let e := Module.finBasis k (TangentTarget W n)
  obtain ⟨D, hD0, hD1⟩ := chartMatrix_finite_lifts W V eq e
  have h0 := formal_jet_parameters W V eq mem ch nul e D 0 hD0
  have h1 := formal_jet_parameters W V eq mem ch nul e D 1 hD1
  haveI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  obtain ⟨s, hs⟩ := (h0.union h1).exists_notMem
  have e0 : ∃ g : JetAut k X n, g • jetPencil W V n s = jetPencil W V n 0 := by
    by_contra h
    exact hs (Or.inl h)
  have e1 : ∃ g : JetAut k X n, g • jetPencil W V n s = jetPencil W V n 1 := by
    by_contra h
    exact hs (Or.inr h)
  obtain ⟨g0, eh0⟩ := e0
  obtain ⟨g1, eh1⟩ := e1
  refine ⟨⟨g1 * g0⁻¹, ?_⟩⟩
  change (g1 * g0⁻¹) • cyclicCut n W = cyclicCut n V
  rw [← jetPencil_zero W V n, ← jetPencil_one W V n, MulAction.mul_smul, ← eh0, inv_smul_smul, eh1]

theorem cyclic_equiv_from_formal_points (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  have p := jetTransport_from_formal_point W V eq mem ch nul
  exact cyclic_right_equivalence_of_stable W V p (paired_actual_stable W V p (actual_open_pieces W ch))

#print axioms jetTransport_from_formal_point
#print axioms cyclic_equiv_from_formal_points
end HigherReconstruction.Moser.InverseLimit

import HigherReconstruction.MoserAlgebraicCorollary

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open HigherReconstruction.Moser.AffineZariski

variable {k : Type*} {X : Type} [Field k] [Fintype X]

/-- Paper Corollary 7.1 on arbitrary (not necessarily order-two) cyclic
series. Chevalley's affine constructible-image open-piece theorem is the
named relative input. The transporter stabilization is obtained from
the actual stabilizer and polynomial truncation, not assumed.
The paper's N >= 1 jets suffice; the n = 0 transporter is obtained by
truncating one genuine 1-jet transporter. -/
theorem cyclic_right_equivalence_from_all_jets71 (W V : WordSeries k X)
    (points : ∀ n : ℕ, 1 ≤ n → Nonempty (TransportAt W V n))
    (ch : ChevalleyOpen k) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  have all : ∀ n, Nonempty (TransportAt W V n) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨g⟩ := points 1 (by decide)
      exact ⟨transportDrop W V 1 0 (by decide) g⟩
    | succ n => exact points (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  exact cyclic_right_equivalence_of_stable W V all
    (paired_actual_stable W V all (actual_open_pieces W ch))

#print axioms cyclic_right_equivalence_from_all_jets71

end HigherReconstruction.Moser.InverseLimit
end

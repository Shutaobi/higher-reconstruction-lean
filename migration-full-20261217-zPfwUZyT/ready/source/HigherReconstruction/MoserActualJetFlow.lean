import HigherReconstruction.MoserPencilChartActual
import HigherReconstruction.MoserJetFlow

/-! Passing the actual finite tangent pencil to the local-flow interface.
Algebraic tangent charts and velocity lifts are constructed, while local
analytic integration and stable images remain separately stated. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix Set Polynomial
open HigherReconstruction.Moser.Pencil
open scoped Matrix

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]
variable [TopologicalSpace k]

def ActualLocalFlow (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (n : ℕ) : Prop :=
  ∀ (o i : Type) [Fintype o] [DecidableEq o] [Fintype i]
    (b : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n)
    (t : k) (B : Matrix i o k),
    let A := affine (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1)
    (sectionDet A B).eval t ≠ 0 →
    ∃ U : Set k, IsOpen U ∧ t ∈ U ∧
      ∀ t' ∈ goodSet A ∩ U, ∃ g : JetAut k X n, g • jetPencil W V n t = jetPencil W V n t'

variable [IsTopologicalRing k] [T1Space k]

theorem jetTransport_from_actual_flow (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val) (n : ℕ)
    (h : ActualLocalFlow W V eq n)
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ) :
    Nonempty (TransportAt W V n) := by
  haveI := finite_tangent W n
  let b := Module.finBasis k (TangentTarget W n)
  obtain ⟨D,h0,h1⟩ := chartMatrix_finite_lifts W V eq b
  obtain ⟨g,hg⟩ := affine_orbit_from_local_flow (jetPencil W V n)
    (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1)
    h0 h1 conn (fun t B ht => h _ _ b D t B ht)
  exact ⟨⟨g, by simpa only [jetPencil_zero, jetPencil_one] using hg⟩⟩

theorem cyclic_equiv_from_actual_flow (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (h : ∀ n, 2 ≤ n → ActualLocalFlow W V eq n)
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ)
    (stable : HigherReconstruction.Spine.StableImages (transportDrop W V)) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  apply cyclic_right_equivalence_of_stable W V _ stable
  apply transport_points_from_order_two
  exact fun n hn => jetTransport_from_actual_flow W V eq n (h n hn) conn

#print axioms jetTransport_from_actual_flow
#print axioms cyclic_equiv_from_actual_flow

end HigherReconstruction.Moser.InverseLimit

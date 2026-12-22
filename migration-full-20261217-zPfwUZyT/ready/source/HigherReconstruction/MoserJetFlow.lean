import HigherReconstruction.MoserCyclicTransporter
import HigherReconstruction.MoserPencilOrbit

/-!
# Actual jet transporters from local flow charts

The parameter pencil lives in the completed-word jet's actual cyclic
quotient and the acting group is the actual JetAut. This module connects
finite-chart local flow to endpoint transporters and the compatible limit.
The remaining inputs are the identification of the tangent matrix for the
pencil, the local analytic flow assertion (with its actual consequence in
this action), cofinite preconnectedness, and stable images of transporters.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set Matrix
open HigherReconstruction.Moser.Pencil
open scoped Matrix

variable {k X : Type*} [Field k]

def jetPencil (W V : WordSeries k X) (n : ℕ) (t : k) : CyclicJet k X n :=
  (1-t) • cyclicCut n W + t • cyclicCut n V

@[simp] theorem jetPencil_zero (W V : WordSeries k X) (n : ℕ) :
    jetPencil W V n 0 = cyclicCut n W := by simp [jetPencil]

@[simp] theorem jetPencil_one (W V : WordSeries k X) (n : ℕ) :
    jetPencil W V n 1 = cyclicCut n V := by simp [jetPencil]

variable [Fintype X] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]

structure JetFlowChart (W V : WordSeries k X) (n : ℕ) where
  out : ℕ
  src : ℕ
  left : Matrix (Fin out) (Fin src) k
  right : Matrix (Fin out) (Fin src) k
  ontoLeft : Function.Surjective fun v => left *ᵥ v
  ontoRight : Function.Surjective fun v => right *ᵥ v
  localFlow : ∀ (t : k) (B : Matrix (Fin src) (Fin out) k),
    (sectionDet (affine left right) B).eval t ≠ 0 →
      ∃ U : Set k, IsOpen U ∧ t ∈ U ∧
        ∀ t' ∈ goodSet (affine left right) ∩ U,
          ∃ g : JetAut k X n, g • jetPencil W V n t = jetPencil W V n t'

omit [Fintype X] in
theorem jetTransport_from_flow (W V : WordSeries k X) (n : ℕ) (c : JetFlowChart W V n)
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ) :
    Nonempty (TransportAt W V n) := by
  obtain ⟨g,hg⟩ := affine_orbit_from_local_flow (jetPencil W V n) c.left c.right
    c.ontoLeft c.ontoRight conn c.localFlow
  exact ⟨⟨g, by simpa only [jetPencil_zero, jetPencil_one] using hg⟩⟩

theorem cyclic_right_equivalence_from_flow (W V : WordSeries k X)
    (charts : ∀ n, 2 ≤ n → Nonempty (JetFlowChart W V n))
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ)
    (stable : HigherReconstruction.Spine.StableImages (transportDrop W V)) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  apply cyclic_right_equivalence_of_stable W V _ stable
  apply transport_points_from_order_two
  intro n hn
  obtain ⟨c⟩ := charts n hn
  exact jetTransport_from_flow W V n c conn

#print axioms jetTransport_from_flow
#print axioms cyclic_right_equivalence_from_flow

end HigherReconstruction.Moser.InverseLimit

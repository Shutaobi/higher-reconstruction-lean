import HigherReconstruction.PeifferNodeAlternating
import HigherReconstruction.PeifferNodeAction
import HigherReconstruction.PeifferNodeOdd

/-! # The actual odd coefficient k[[s]], with both actions and the zero obstruction
There is no AR or geometric hypothesis. Any lift of a quotient element
has the same action on a cycle as a fixed lift of its restriction, by
the Peiffer identity. The transverse functional is thus a bimodule
equivalence. This proves vanishing for every choice of both sections.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]
open PeifferBar

theorem represent (x : Λ) :
    ∃ c : r.base, W.fragment.q x = W.fragment.q (Y.j c.val) ∧
        r.eval c.val = Y.series (W.fragment.q x) := by
  obtain ⟨c,h⟩ := line_lifts r (Y.series (W.fragment.q x))
  refine ⟨c,Y.series.injective ?_,h⟩
  change _ = Y.onH (W.fragment.q (Y.j c.val))
  rw [Y.onH_q,Y.sign_j,h]

variable (P : r.Axes)

set_option maxHeartbeats 650000

theorem both (x : Λ) (u : LinearMap.ker W.bd) :
    Y.β P (W.fragment.lbar x u.val) = Y.series (W.fragment.q x)*Y.odd P u ∧
    Y.β P (W.fragment.rbar x u.val) = Y.odd P u*Y.series (W.fragment.q x) := by
  obtain ⟨c,h,g⟩ := Y.represent x
  obtain ⟨a,b⟩ := kernel_action_independent W.fragment.quotientAction W.bd.toAddMonoidHom
    W.fragment.peiffer _ u.property x (Y.j c.val)
    ((W.fragment.exactAt _).mp (by rw [map_sub,h,sub_self]))
  change W.fragment.lbar x u.val=W.fragment.lbar (Y.j c.val) u.val at a
  change W.fragment.rbar x u.val=W.fragment.rbar (Y.j c.val) u.val at b
  have e : Y.β P u.val = Y.odd P u := rfl
  exact ⟨(congrArg (Y.β P) a).trans ((Y.β_left P c u.val).trans (congrArg₂ (·*·) g e)),
    (congrArg (Y.β P) b).trans ((Y.β_right P c u.val).trans (congrArg₂ (·*·) e g))⟩

variable (s : W.fragment.extension.Choice)

def bimodule : FixedPhi.Change (Kernel.actions s) (regular k) Y.series where
  centre := RingEquiv.refl k
  coeff := {
    e := (Y.odd P).toAddEquiv
    left x u := by
      have h := (Y.both P (s.σ x) u).1
      have e : W.fragment.q (s.σ x) = x := s.lift x
      rw [e] at h
      exact h
    right u x := by
      have h := (Y.both P (s.σ x) u).2
      have e : W.fragment.q (s.σ x) = x := s.lift x
      rw [e] at h
      exact h }
  kcomm := map_smul (Y.odd P)
  ccomm := map_smul (Y.odd P)

include Y P in
theorem all_zero : Subsingleton (Kernel.actions s).HH3 := by
  letI := regular_vanishes (k:=k)
  exact (Y.bimodule P s).transportEquiv.injective.subsingleton

include Y P in
theorem alternating_nonzero : Nontrivial (LinearMap.ker W.bd) := by
  have h := Y.generator P
  exact ⟨⟨Y.delta 1,Y.cycle 1⟩,0,by
    intro e
    rw [e,map_zero] at h
    exact zero_ne_one h⟩

include Y P in
theorem first_zero (v : W.fragment.extension.Choice) :
    W.fragment.extension.cls s v = 0 := by
  letI := Y.all_zero P s
  exact (Kernel.gamma_zero_iff s v).mp (Subsingleton.elim _ _)

#print axioms bimodule
#print axioms first_zero
#print axioms alternating_nonzero
end Auslander
end HigherReconstruction.ResidueDual.Node

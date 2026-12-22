import HigherReconstruction.DiagonalAngularStarRealAxis

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealAxis
open MeasureTheory

/-- The sole ground coordinate, with the single aerial point fixed at (0,1). -/
def axisPoint (t : ℝ) : OpenChart ℝ 0 1 :=
  (orderedEquiv (K := ℝ) zero_lt_one 1).symm ⟨fun _ => t, by
    intro i j hij
    have e : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl i hij).elim⟩

@[simp] theorem axisPoint_coord (t : ℝ) : (axisPoint t).val (.inr 0) = t := rfl

theorem axisPoint_inverse (x : OpenChart ℝ 0 1) :
    axisPoint (x.val (.inr 0)) = x := by
  apply Subtype.ext
  funext e
  rcases e with ⟨i, _⟩ | i
  · exact Fin.elim0 i
  · have h : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

/-- Pull back the integral along the canonical real coordinate, then divide
once by 2π for this one-edge graph. No higher-dimensional chart axiom. -/
def oneVolume : HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Measure ℝ ℝ 0 1 where
  integrate f := axis (fun t => f (axisPoint t)) / (2 * Real.pi)
  zero := by simp [axis]
  scalar := RingHom.id ℝ

theorem one_graph_weight : oneVolume.weight (graph 1) = 1 := by
  rw [Star.weight]
  change axis (fun t : ℝ => ∏ i : Fin 1, 2 / ((axisPoint t).val (.inr i)^2 + 1)) /
    (2 * Real.pi) = 1
  simp only [Fin.prod_univ_one, axisPoint_coord]
  change axis (cauchy (K := ℝ)) / (2 * Real.pi) = 1
  rw [one_axis, div_self tau_pos.ne']

#print axioms axisPoint_inverse
#print axioms one_graph_weight
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealAxis
end

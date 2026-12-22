import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairTangentWitness31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! One actual S2 zero coefficient. If two distinct original edge slots
have the same retained aerial source and point to the two labels in the
adjacent collapsing ground pair, their normalized angular rows agree
on every tangent vector of this exact face. The determinant of those
same ordered rows is zero. This does not apply if the sources differ. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
open scoped Classical

variable {b n : ℕ}

theorem cf31A5GroundPairDuplicateBoundaryCoeff_zero31
    (l : Fin n) (G : Graph b (n+1)) (G₀ : Graph b n)
    (e₁ e₂ : Slot b (n+1)) (e₀ : Slot b n)
    (hne : e₁ ≠ e₂) (hsrc₁ : G.src e₁ = G₀.src e₀) (hsrc₂ : G.src e₂ = G₀.src e₀)
    (hdst₁ : G.dst e₁ = Sum.inr l.castSucc) (hdst₂ : G.dst e₂ = Sum.inr l.succ)
    (hout : G₀.dst e₀ = Sum.inr l)
    (x : OpenChart ℝ b n) (U : Set (Chart ℝ b n)) (hU : IsOpen U) (hx : x.val ∈ U)
    (hchart : U ⊆ actualRealChartDomain31 b n)
    (Θ : Slot b (n+1) → Chart ℝ b n × ℝ → ℝ × ℝ)
    (L : Slot b (n+1) → (Chart ℝ b n × ℝ) →L[ℝ] ℝ × ℝ)
    (h₁ : HasFDerivAt (Θ e₁) (L e₁) (x.val, 0))
    (h₂ : HasFDerivAt (Θ e₂) (L e₂) (x.val, 0))
    (hcont₁ : ∀ z ∈ U, ContinuousWithinAt (fun ρ => Θ e₁ (z, ρ)) (Set.Ioi (0 : ℝ)) 0)
    (hcont₂ : ∀ z ∈ U, ContinuousWithinAt (fun ρ => Θ e₂ (z, ρ)) (Set.Ioi (0 : ℝ)) 0)
    (hread₁ : ∀ z ∈ U, (fun ρ => Θ e₁ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ρ => cf31PrintedEdgePhase G (cf31A5GroundPairExpand l z ρ) e₁))
    (hread₂ : ∀ z ∈ U, (fun ρ => Θ e₂ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ρ => cf31PrintedEdgePhase G (cf31A5GroundPairExpand l z ρ) e₂))
    (v : Slot b (n+1) → Chart ℝ b n) :
    (Matrix.of (fun q j =>
      cf31CircleForm (Θ q (x.val, 0)) (L q (v j, 0)) / (2 * Real.pi)) :
      Matrix (Slot b (n+1)) (Slot b (n+1)) ℝ).det = 0 := by
  have hr₁ (z : Chart ℝ b n) (hz : z ∈ U) :
      (fun ρ => Θ e₁ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun ρ => cf31A5GroundPairOriginalPhase l (G₀.src e₀) l.castSucc (z, ρ)) := by
    refine (hread₁ z hz).trans (Filter.Eventually.of_forall fun ρ => ?_)
    change cf31HarmonicPairPhase (aerial (cf31A5GroundPairExpand l z ρ) (G.src e₁))
      (point (cf31A5GroundPairExpand l z ρ) (G.dst e₁)) = _
    rw [hsrc₁, hdst₁, cf31A5GroundPairExpand_aerial31]
  have hr₂ (z : Chart ℝ b n) (hz : z ∈ U) :
      (fun ρ => Θ e₂ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun ρ => cf31A5GroundPairOriginalPhase l (G₀.src e₀) l.succ (z, ρ)) := by
    refine (hread₂ z hz).trans (Filter.Eventually.of_forall fun ρ => ?_)
    change cf31HarmonicPairPhase (aerial (cf31A5GroundPairExpand l z ρ) (G.src e₂))
      (point (cf31A5GroundPairExpand l z ρ) (G.dst e₂)) = _
    rw [hsrc₂, hdst₂, cf31A5GroundPairExpand_aerial31]
  obtain ⟨ht₁, ht₂⟩ := cf31A5GroundPairTangentWitness31 l G₀ e₀ hout x U hU hx hchart
    (Θ e₁) (Θ e₂) (L e₁) (L e₂) h₁ h₂ hcont₁ hcont₂ hr₁ hr₂
  apply Matrix.det_zero_of_row_eq hne
  funext j
  change cf31CircleForm (Θ e₁ (x.val, 0)) (L e₁ (v j, 0)) / (2 * Real.pi) =
    cf31CircleForm (Θ e₂ (x.val, 0)) (L e₂ (v j, 0)) / (2 * Real.pi)
  rw [ht₁ (v j), ht₂ (v j)]

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairDuplicateBoundaryCoeff_zero31

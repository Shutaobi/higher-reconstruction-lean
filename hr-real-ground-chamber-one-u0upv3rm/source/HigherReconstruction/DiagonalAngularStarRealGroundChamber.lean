import HigherReconstruction.DiagonalAngularStarRealGroundFubini

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory

theorem measurableSet_strictChamber (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  let S : (Fin n × Fin n) → Set (Fin n → ℝ) := fun ij =>
    if ij.1 < ij.2 then {x | x ij.1 < x ij.2} else Set.univ
  have hS : (⋂ ij, S ij) = {x : Fin n → ℝ | StrictMono x} := by
    ext x
    rw [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h i j hij
      simpa [S, hij] using h (i, j)
    · intro h ij
      by_cases hij : ij.1 < ij.2
      · simpa [S, hij] using h hij
      · simp [S, hij]
  rw [← hS]
  apply MeasurableSet.iInter
  intro ij
  by_cases hij : ij.1 < ij.2
  · simpa only [S, if_pos hij] using
      (measurableSet_lt (measurable_pi_apply (X := fun _ : Fin n => ℝ) ij.1)
        (measurable_pi_apply (X := fun _ : Fin n => ℝ) ij.2))
  · simp [S, hij]

/-- Pull back a coordinate permutation. The library equivalence transports the
index in the opposite direction to the literal precomposition in chamber_partition. -/
def groundPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm

theorem groundPermute_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    groundPermute σ x = x ∘ σ := by
  funext j
  simpa only [groundPermute, Equiv.symm_apply_apply, Function.comp_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin n => ℝ) x (σ j))

theorem groundPermute_measurePreserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (groundPermute σ) (groundProduct n) (groundProduct n) := by
  simpa only [groundPermute, groundProduct] using
    (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : MeasureTheory.Measure ℝ)) σ.symm)

theorem chamber_integrable (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => chamber x) (groundProduct n) := by
  have heq : (fun x : Fin n → ℝ => chamber x) =
      Set.indicator {x : Fin n → ℝ | StrictMono x} (fun x => kernel x) := by
    funext x
    by_cases hx : StrictMono x
    · have hm : x ∈ {x : Fin n → ℝ | StrictMono x} := hx
      rw [chamber, if_pos hx, Set.indicator_of_mem hm]
    · have hm : x ∉ {x : Fin n → ℝ | StrictMono x} := hx
      rw [chamber, if_neg hx, Set.indicator_of_notMem hm]
  rw [heq]
  exact (kernel_integrable n).indicator (measurableSet_strictChamber n)

theorem chamber_reorder_integrable {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Integrable (fun x : Fin n → ℝ => chamber (x ∘ σ)) (groundProduct n) := by
  have h : Integrable (fun x : Fin n → ℝ => chamber (groundPermute σ x)) (groundProduct n) :=
    (groundPermute_measurePreserving σ).integrable_comp_of_integrable (chamber_integrable n)
  simpa only [groundPermute_apply] using h

theorem chamber_reorder_integral {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∫ x : Fin n → ℝ, chamber (x ∘ σ) ∂(groundProduct n)) =
      ∫ x : Fin n → ℝ, chamber x ∂(groundProduct n) := by
  have h : (∫ x : Fin n → ℝ, chamber (groundPermute σ x) ∂(groundProduct n)) =
      ∫ x : Fin n → ℝ, chamber x ∂(groundProduct n) :=
    (groundPermute_measurePreserving σ).integral_comp' (fun x : Fin n → ℝ => chamber x)
  simpa only [groundPermute_apply] using h

#print axioms measurableSet_strictChamber
#print axioms groundPermute_apply
#print axioms groundPermute_measurePreserving
#print axioms chamber_integrable
#print axioms chamber_reorder_integrable
#print axioms chamber_reorder_integral
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end

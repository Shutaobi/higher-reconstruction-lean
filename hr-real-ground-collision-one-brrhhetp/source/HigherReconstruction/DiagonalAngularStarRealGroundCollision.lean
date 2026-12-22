import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGroundCollision
open MeasureTheory

variable {n : ℕ}

abbrev coordinateProduct (m : ℕ) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin m => (volume : MeasureTheory.Measure ℝ))

def splitCollision (j : Fin n) : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = p.2 j}

private theorem splitCollision_measurable (j : Fin n) : MeasurableSet (splitCollision j) :=
  measurableSet_eq_fun measurable_fst ((measurable_pi_apply j).comp measurable_snd)

private theorem section_singleton (j : Fin n) (u : Fin n → ℝ) :
    (fun t : ℝ => (t, u)) ⁻¹' splitCollision j = {u j} := by
  ext t
  simp [splitCollision]

theorem split_collision_null (j : Fin n) :
    ((volume : MeasureTheory.Measure ℝ).prod (coordinateProduct n)) (splitCollision j) = 0 := by
  rw [MeasureTheory.Measure.prod_apply_symm (splitCollision_measurable j)]
  simp only [section_singleton, measure_singleton, lintegral_zero]

def collisionAt (i : Fin (n + 1)) (j : Fin n) : Set (Fin (n + 1) → ℝ) :=
  {x | x i = x (i.succAbove j)}

theorem collision_coordinate_null (i : Fin (n + 1)) (j : Fin n) :
    coordinateProduct (n + 1) (collisionAt i j) = 0 := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e (coordinateProduct (n + 1))
      ((volume : MeasureTheory.Measure ℝ).prod (coordinateProduct n)) :=
    measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : MeasureTheory.Measure ℝ)) i
  have he : e ⁻¹' splitCollision j = collisionAt i j := by
    ext x
    rfl
  rw [← he, ← MeasureTheory.Measure.map_apply e.measurable (splitCollision_measurable j), hp.map_eq]
  exact split_collision_null j

#print axioms split_collision_null
#print axioms collision_coordinate_null
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGroundCollision
end

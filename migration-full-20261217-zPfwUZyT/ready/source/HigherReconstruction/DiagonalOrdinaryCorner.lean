import HigherReconstruction.DiagonalOrdinaryOrigin

/-!
# The closed-point vacuum row and top column in ordinary B
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable {b : I → P k I}
open KoszulExteriorCone

theorem peak_row {A : Type*} [CommRing A] (x : End A I) (i j : Leg I) :
    coeffs (peak A I * x) i j = if i = ceilIdx I then coeffs x (floorIdx I) j else 0 := by
  rw [coeffs,Module.End.mul_apply,peak_eval,map_smul,Finsupp.smul_apply,smul_eq_mul,
    omegaForm,Module.Basis.repr_self,Finsupp.single_apply,coeffs,floorIdx,aug_coord]
  unfold ceilIdx
  split <;> simp_all [eq_comm]

theorem peak_column {A : Type*} [CommRing A] (x : End A I) (i j : Leg I) :
    coeffs (x * peak A I) i j = if j = floorIdx I then coeffs x i (ceilIdx I) else 0 := by
  rw [coeffs,Module.End.mul_apply,peak_eval,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,
    ← aug_coord,Module.Basis.repr_self,Finsupp.single_apply,omegaForm,coeffs]
  unfold floorIdx ceilIdx
  split <;> simp_all

namespace Side

def sample (t : Side) (f : ordinary k I) (i : Leg I) : Periodic k :=
  match t with
  | first => origin k I (coeffs f (floorIdx I) i)
  | second => origin k I (coeffs f i (ceilIdx I))

def cap (t : Side) (f : ordinary k I) : ordinary k I :=
  match t with
  | first => peak (P k I) I * f
  | second => f * peak (P k I) I

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem sample_zero (t : Side) (f : ordinary k I) :
    (∀ i, sample t f i = 0) ↔ small k I (cap t f) = 0 := by
  constructor
  · intro h
    apply coeffs_ext
    intro i j
    rw [small_entry]
    cases t
    · rw [cap,peak_row]
      split
      · exact (h j).trans (by simp [coeffs])
      · simp [coeffs]
    · rw [cap,peak_column]
      split
      · exact (h i).trans (by simp [coeffs])
      · simp [coeffs]
  · intro h i
    have he (i j) := (small_entry (cap t f) i j).symm.trans
      (congrArg (fun x => coeffs x i j) h)
    cases t
    · have hx := he (ceilIdx I) i
      rw [cap,peak_row,if_pos rfl] at hx
      exact hx.trans (by simp [coeffs])
    · have hx := he i (floorIdx I)
      rw [cap,peak_column,if_pos rfl] at hx
      exact hx.trans (by simp [coeffs])

theorem cap_sub (t : Side) (x y : ordinary k I) : cap t (x-y) = cap t x - cap t y := by
  cases t
  · exact mul_sub _ _ _
  · exact sub_mul _ _ _

theorem cap_forget [DecidableEq I] (t : Side) (x : ordinary k I) (i : I) :
    cap t (create (idx t i) x) = 0 := by
  apply LinearMap.ext
  intro v
  cases t
  · change omegaForm (Target k I) I * (ExteriorAlgebra.ι (Target k I) (e (P k I) i) * x v) = 0
    rw [← mul_assoc,omega_right,zero_mul]
  · change parity x (ExteriorAlgebra.ι (Target k I) (e (P k I) i) * (omegaForm (Target k I) I * v)) = 0
    rw [← mul_assoc,omega_left,zero_mul,map_zero]

#print axioms sample_zero
#print axioms cap_forget
end Side
end
end HigherReconstruction.DiagonalOrdinary

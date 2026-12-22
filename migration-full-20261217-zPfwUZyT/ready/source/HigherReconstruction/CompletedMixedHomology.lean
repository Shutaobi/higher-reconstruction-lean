import HigherReconstruction.CompletedMixedReduction

/-!
# Actual lift and boundary detection for the mixed diagonal reduction

The acyclic-kernel criterion is discharged by elementary chain
lifting, not an assumed cohomology comparison.
-/

namespace HigherReconstruction.CompletedMixedHomology

open CompletedDiagonalOperators CompletedDiagonalFormal CompletedDiagonalSpecialization
open CompletedMixedReduction PairedExteriorReduction CompletedMixedCoordinates
open FormalDiagonalHessian KoszulHessian

noncomputable section

section General

variable {R T A B : Type*} [CommRing R] [CommRing T]
  [AddCommGroup A] [AddCommGroup B] [Module R A] [Module T B]
  {f : R →+* T} {d : A →ₗ[R] A} {e : B →ₗ[T] B}

theorem lift_cycle (q : Reduction f d e) (sq : ∀ x, d (d x) = 0)
    (y : B) (hy : e y = 0) : ∃ x, d x = 0 ∧ q.proj x = y := by
  obtain ⟨x, hx⟩ := q.onto y
  have hdx : q.proj (d x) = 0 := by rw [q.chain, hx, hy]
  obtain ⟨z, hz, hqz⟩ := q.kernel_exact (d x) (sq x) hdx
  refine ⟨x - z, ?_, ?_⟩
  · rw [map_sub, hz, sub_self]
  · rw [map_sub, hx, hqz, sub_zero]

theorem reflect_boundary (q : Reduction f d e) (sq : ∀ x, d (d x) = 0)
    (x : A) (hx : d x = 0) (y : B) (hy : e y = q.proj x) :
    ∃ z, d z = x := by
  obtain ⟨v, hqv⟩ := q.onto y
  have hdz : d (x - d v) = 0 := by rw [map_sub, hx, sq v, sub_self]
  have hqz : q.proj (x - d v) = 0 := by rw [map_sub, q.chain, hqv, hy, sub_self]
  obtain ⟨z, hz, _⟩ := q.kernel_exact _ hdz hqz
  exact ⟨z + v, by rw [map_add, hz, sub_add_cancel]⟩

end General

section Actual

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem actual_lift_cycle (F : P k I) (y : Ext (Target k I) (TargetVectors k I))
    (hy : contract (row (diagonalWeight F)) y = 0) :
    ∃ x, delta (DDelta (embedPotential F)) x = 0 ∧ (endMixedReduction F).proj x = y :=
  lift_cycle (endMixedReduction F) (endDelta_square (embedPotential F)) y hy

theorem actual_reflect_boundary (F : P k I) (x : Ops (S k I) (SourceVectors k I))
    (hx : delta (DDelta (embedPotential F)) x = 0)
    (y : Ext (Target k I) (TargetVectors k I))
    (hy : contract (row (diagonalWeight F)) y = (endMixedReduction F).proj x) :
    ∃ z, delta (DDelta (embedPotential F)) z = x :=
  reflect_boundary (endMixedReduction F) (endDelta_square (embedPotential F)) x hx y hy

end Actual

#print axioms actual_lift_cycle
#print axioms actual_reflect_boundary

end

end HigherReconstruction.CompletedMixedHomology


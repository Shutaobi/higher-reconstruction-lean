import HigherReconstruction.DiagonalBRTVLiteralNativeEndCoeffUnit21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlotDifferential21
import HigherReconstruction.DiagonalBRTVNativeScalarBoundaryJet21

/-! Transport the actual degree-minus-one scalar homotopies by the
original coefficient-entry map, then apply the original cycle action
on both exact labels. The same total-degree order works on both sides,
without flatness or a coefficient action on a categorical route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar idP)
open scoped Pointwise
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] {F : A}
  {k : Type w} {K : Type z} [Field k] [Field K]

theorem literalNativeEndCoeff_d21 (g : A →+* B) (φ : k →+* A) (ψ : K →+* B)
    (Q : Label F) (n : ℤ) (x : Ar (castProbe Q) (castProbe Q) n) :
    (H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g Q))).d n
      (literalNativeEndCoeff21 g Q n x) =
    literalNativeEndCoeff21 g Q (n+1) ((H (castProbe Q) (castProbe Q)).d n x) := by
  let U := castProbe Q
  let Q₁ := literalEntryCoeffLabel21 g Q
  let V := castProbe Q₁
  let e := equiv U U n
  let e₁ := equiv V V (n+1)
  have hd := literalMatrixSlotDifferential_coefficient21 φ g ψ Q Q n (e x)
  change literalEntryCoeffSlot21 g Q.down.size Q.down.size (n+1)
    (equiv U U (n+1) ((H U U).d n (e.symm (e x)))) =
    e₁ ((H V V).d n (literalNativeEndCoeff21 g Q n x)) at hd
  rw [e.symm_apply_apply] at hd
  apply e₁.injective
  calc
    _ = literalEntryCoeffSlot21 g Q.down.size Q.down.size (n+1)
        (equiv U U (n+1) ((H U U).d n x)) := hd.symm
    _ = _ := (e₁.apply_symm_apply _).symm

theorem literalNativeEndCoeff_scalarBoundary21 (g : A →+* B) (φ : k →+* A) (ψ : K →+* B)
    (Q : Label F) (a : A) (w : Ar (castProbe Q) (castProbe Q) (-1))
    (hw : (H (castProbe Q) (castProbe Q)).d (-1) w = a • idP (castProbe Q)) :
    (H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g Q))).d (-1)
      (literalNativeEndCoeff21 g Q (-1) w) = g a • idP (castProbe (literalEntryCoeffLabel21 g Q)) := by
  calc
    _ = literalNativeEndCoeff21 g Q 0 ((H (castProbe Q) (castProbe Q)).d (-1) w) :=
      literalNativeEndCoeff_d21 g φ ψ Q (-1) w
    _ = _ := by
      rw [hw,(literalNativeEndCoeff21 g Q 0).map_smulₛₗ,literalNativeEndCoeff_id21]

section Completed
variable {I : Type u} [Algebra k K] {f : P k I}
local notation "g₀" => MvPowerSeries.map (σ:=I) (algebraMap k K)
local notation "φ₀" => algebraMap k (P k I)
local notation "ψ₀" => algebraMap K (P K I)

theorem literalCompletedCoordinateBoundaries_extend21 (Q : Label f) (N : ℕ)
    (h : ∀ i : I, ∃ w : Ar (castProbe Q) (castProbe Q) (-1),
      (H (castProbe Q) (castProbe Q)).d (-1) w = ((MvPowerSeries.X i : P k I)^N) • idP (castProbe Q)) :
    let V := castProbe (literalEntryCoeffLabel21 g₀ Q)
    ∀ i : I, ∃ w : Ar V V (-1),
      (H V V).d (-1) w = ((MvPowerSeries.X i : P K I)^N) • idP V := by
  dsimp only
  intro i
  obtain ⟨w,hw⟩ := h i
  refine ⟨literalNativeEndCoeff21 g₀ Q (-1) w, ?_⟩
  simpa only [map_pow,MvPowerSeries.map_X] using
    literalNativeEndCoeff_scalarBoundary21 g₀ φ₀ ψ₀ Q _ w hw

variable [Fintype I]

theorem literalCompletedCoordinateJet_sameOrder21 (Q : Label f) (N : ℕ)
    (h : ∀ i : I, ∃ w : Ar (castProbe Q) (castProbe Q) (-1),
      (H (castProbe Q) (castProbe Q)).d (-1) w = ((MvPowerSeries.X i : P k I)^N) • idP (castProbe Q))
    (n : ℤ) :
    let U := castProbe Q
    let V := castProbe (literalEntryCoeffLabel21 g₀ Q)
    let N₁ := Projector.step (Finset.univ : Finset I) N
    (IsLocalRing.maximalIdeal (P k I)) ^ N₁ •
        (⊤ : Submodule (P k I) (DiagonalClasses.H (H U U) (n+1))) = ⊥ ∧
    (IsLocalRing.maximalIdeal (P K I)) ^ N₁ •
        (⊤ : Submodule (P K I) (DiagonalClasses.H (H V V) (n+1))) = ⊥ :=
  ⟨nativeScalarCoordinateBoundaries_totalJet21 (castProbe Q) N h n,
    nativeScalarCoordinateBoundaries_totalJet21 (castProbe (literalEntryCoeffLabel21 g₀ Q)) N
      (literalCompletedCoordinateBoundaries_extend21 Q N h) n⟩

end Completed

#print axioms literalNativeEndCoeff_d21
#print axioms literalNativeEndCoeff_scalarBoundary21
#print axioms literalCompletedCoordinateBoundaries_extend21
#print axioms literalCompletedCoordinateJet_sameOrder21

end HigherReconstruction.PointRecovery.Morita.Z2
end

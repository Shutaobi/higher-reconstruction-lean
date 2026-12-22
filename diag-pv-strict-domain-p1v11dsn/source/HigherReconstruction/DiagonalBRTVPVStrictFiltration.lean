import HigherReconstruction.DiagonalBRTVPVWeight
import HigherReconstruction.DiagonalBRTVUnfold
import HigherReconstruction.DiagonalTargetPoint
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Filtered lifting for the literal odd block of the chosen
stabilization: the even output bounds the odd input because the
reverse block lowers exterior degree by at most one and the square
is the nonzero potential. This is used before taking the quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Fold.PVWeight
open FormalDiagonalHessian CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalMixed DiagonalWeights DiagonalExterior ExteriorFiniteBasis
open scoped Classical

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
  {F : P k I} {b : I → P k I} (hb : Splits F b)

local notation "U" => HigherReconstruction.PointRecovery.point hb
local notation "B" => exteriorPiBasis (Target k I) I

def AtLeast (n t : ℤ) (x : (U).obj.part n) : Prop :=
  ∀ i : Leg I, len I i < t → (B).repr x.val i = 0

private theorem apply_lower_bound {x : Space k I} {t : ℤ}
    (h : ∀ j : Leg I, len I j < t → (B).repr x j = 0)
    (i : Leg I) (hi : len I i < t - 1) : (B).repr (D b x) i = 0 := by
  classical
  conv_lhs => rw [← (B).sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, Finsupp.smul_apply]
  change ((B).repr x j) • coeffs (D b) i j = 0
  by_cases hj : len I j < t
  · rw [h j hj, zero_smul]
  · rw [DiagonalOrdinary.PVWeight.banded b i j (by omega) (by omega), smul_zero]

theorem reverse_lowers_at_most_one {t : ℤ} {x : (U).obj.part 0}
    (h : AtLeast hb 0 t x) : AtLeast hb (-1) (t - 1) (Fold.d₀ U x) := by
  intro i hi
  change (B).repr (((AddMonoidAlgebra.single (-1) (1 : P k I)) : Target k I) •
    D b x.val) i = 0
  rw [map_smul, Finsupp.smul_apply, apply_lower_bound (b := b) h i hi, smul_zero]

theorem fold_input_support (nz : F ≠ 0) {t : ℤ} {y : (U).obj.part (-1)}
    (h : AtLeast hb 0 t (Fold.d₁ U y)) : AtLeast hb (-1) (t - 1) y := by
  intro i hi
  have z := reverse_lowers_at_most_one hb h i hi
  rw [Fold.square' U y] at z
  change (B).repr (F • y.val) i = 0 at z
  rw [← IsScalarTower.algebraMap_smul (Target k I) F y.val, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at z
  have mono : Mono ((-1 : ℤ) + len I i) ((B).repr y.val i) := Fold.weight U (-1) y i
  let q := ((-1 : ℤ) + len I i) / 2
  have pack : (B).repr y.val i = AddMonoidAlgebra.single q ((B).repr y.val i q) := mono.pack
  change (B).repr y.val i = 0
  rw [pack] at z ⊢
  change AddMonoidAlgebra.single (0 : ℤ) F *
    AddMonoidAlgebra.single q ((B).repr y.val i q) = 0 at z
  rw [AddMonoidAlgebra.single_mul_single, zero_add] at z
  have zz : F * (B).repr y.val i q = 0 := by
    simpa [AddMonoidAlgebra.single_apply] using
      congrArg (fun a : Target k I => a q) z
  rw [(mul_eq_zero.mp zz).resolve_left nz, AddMonoidAlgebra.single_zero]

/-- The input cut is forced at fixed output, retaining the return
equation on that same element. It is not an assertion that the entire
input cut maps inside the output cut. -/
theorem range_at_cut (nz : F ≠ 0) {t : ℤ} {z : (U).obj.part 0}
    (h : AtLeast hb 0 t z) :
    z ∈ LinearMap.range (Fold.d₁ U) ↔
      ∃ y : (U).obj.part (-1), AtLeast hb (-1) (t - 1) y ∧ Fold.d₁ U y = z := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, fold_input_support hb nz h, rfl⟩
  · rintro ⟨y, _, e⟩
    exact ⟨y,e⟩

#print axioms reverse_lowers_at_most_one
#print axioms fold_input_support
#print axioms range_at_cut
end HigherReconstruction.PointRecovery.Morita.Fold.PVWeight
end

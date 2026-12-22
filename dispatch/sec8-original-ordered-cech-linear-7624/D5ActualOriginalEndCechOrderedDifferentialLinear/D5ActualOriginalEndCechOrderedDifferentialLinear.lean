import D5ActualOriginalEndCechStacksTupleDifferential

/-! Additive linear packaging of the actual strictly increasing tuple
differential. Both its cycle and boundary tests are the ones on the
original same-End sections, with the same signs and restrictions.
This does not introduce a derived or vanishing hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "N" => NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤
local notation "O" => NativeD5OriginalEndCechOrderedSlots K T
local notation "e" => nativeD5OriginalEndCechOrderedAddEquiv K T
local notation "d" => nativeD5OriginalEndSheafTopDifferential K T

def nativeD5OriginalEndCechOrderedDifferentialLinear (n : ℕ) :
    O n →ₗ[ℤ] O (n + 1) :=
  ((e (n + 1)).toAddMonoidHom.comp
    ((d n).toAddMonoidHom.comp (e n).symm.toAddMonoidHom)).toIntLinearMap

theorem nativeD5OriginalEndCechOrderedDifferentialLinear_cochain
    (n : ℕ) (x : N n) :
    nativeD5OriginalEndCechOrderedDifferentialLinear K T n (e n x) =
      e (n + 1) (d n x) := by
  change e (n + 1) (d n ((e n).symm (e n x))) = e (n + 1) (d n x)
  rw [(e n).symm_apply_apply]

theorem nativeD5OriginalEndCechOrderedDifferentialLinear_apply
    (n : ℕ) (x : O n) :
    nativeD5OriginalEndCechOrderedDifferentialLinear K T n x =
      nativeD5OriginalEndCechOrderedDifferential K T n x := by
  obtain ⟨y, rfl⟩ := (e n).surjective x
  exact (nativeD5OriginalEndCechOrderedDifferentialLinear_cochain K T n y).trans
    (nativeD5OriginalEndCechOrderedDifferential_compare K T n y)

theorem nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff
    (n : ℕ) (x : N n) :
    nativeD5OriginalEndCechOrderedDifferentialLinear K T n (e n x) = 0 ↔ d n x = 0 := by
  rw [nativeD5OriginalEndCechOrderedDifferentialLinear_cochain]
  exact map_eq_zero_iff (e (n + 1)) (e (n + 1)).injective

theorem nativeD5OriginalEndCechOrderedDifferentialLinear_boundary_iff
    (n : ℕ) (y : N (n + 1)) :
    (∃ x, nativeD5OriginalEndCechOrderedDifferentialLinear K T n x = e (n + 1) y) ↔
      ∃ x, d n x = y := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := (e n).surjective x
    exact ⟨z, (e (n + 1)).injective
      ((nativeD5OriginalEndCechOrderedDifferentialLinear_cochain K T n z).symm.trans hx)⟩
  · rintro ⟨z, hz⟩
    exact ⟨e n z, (nativeD5OriginalEndCechOrderedDifferentialLinear_cochain K T n z).trans
      (congrArg (fun w : N (n + 1) => e (n + 1) w) hz)⟩

def nativeD5OriginalEndCechOrderedPositiveCoh (n : ℕ) :=
  Coh (nativeD5OriginalEndCechOrderedDifferentialLinear K T n)
    (nativeD5OriginalEndCechOrderedDifferentialLinear K T (n + 1))

#print axioms nativeD5OriginalEndCechOrderedDifferentialLinear_apply
#print axioms nativeD5OriginalEndCechOrderedDifferentialLinear_cochain
#print axioms nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff
#print axioms nativeD5OriginalEndCechOrderedDifferentialLinear_boundary_iff
#print axioms nativeD5OriginalEndCechOrderedPositiveCoh
end HigherReconstruction.D5ActualAffine
end

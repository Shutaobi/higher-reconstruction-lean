import D5ActualOriginalEndCechOrderedDifferentialLinear

/-! Exactness at the original degree-one End slot is preserved by
the already checked evaluation on strictly increasing tuples. This
uses the exact cycle and boundary tests, not any derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "dO" => nativeD5OriginalEndCechOrderedDifferential K T
local notation "e" => nativeD5OriginalEndCechOrderedAddEquiv K T

theorem nativeD5OriginalEndCechOrderedExactOne_of_native (h : Function.Exact (dN 0) (dN 1)) :
    Function.Exact (dO 0) (dO 1) := by
  intro y
  obtain ⟨x,rfl⟩ := (e 1).surjective y
  have hc : dO 1 (e 1 x) = 0 ↔ dN 1 x = 0 := by
    rw [← nativeD5OriginalEndCechOrderedDifferentialLinear_apply K T 1 (e 1 x)]
    exact nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff K T 1 x
  have hb : (∃ a, dO 0 a = e 1 x) ↔ (∃ a, dN 0 a = x) := by
    simpa only [nativeD5OriginalEndCechOrderedDifferentialLinear_apply] using
      nativeD5OriginalEndCechOrderedDifferentialLinear_boundary_iff K T 0 x
  exact hc.trans ((h x).trans hb.symm)

#print axioms nativeD5OriginalEndCechOrderedExactOne_of_native
end HigherReconstruction.D5ActualAffine
end

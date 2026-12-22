import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue

/-! A boundary in the genuine native negative-one coefficient row
maps to zero in the original End under the same supplied Raw F.
The comparison is valid on the whole completed boundary,
independently of a chosen potential or opposite-arrow frame. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

local notation "Γq" => (PCDual.GZ.gamma q)

theorem originalRawChosenZeroArrayValue_boundary_zero
    (x : (PCDual.GZ.gamma q).Path → k) (hx : homogeneous (-1) x) :
    originalRawChosenZeroArrayValue E F (degreeProjection 0 (E.d x)) = 0 := by
  let z : ZeroArray k Γq := degreeProjection 0 (E.d x)
  have hz : z ∈ boundariesZero E := by
    refine ⟨degreeProjection (-1) x, ?_⟩
    change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) x))) = z
    rw [extend_project (-1) hx]
  have hz₀ : ((boundariesZero E).mkQ z : HZero E) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  change originalRawChosenHZeroEquiv E F ((boundariesZero E).mkQ z) = 0
  rw [hz₀, map_zero]

theorem originalRawChosenPCBoundaryValue_zero
    (x : (PCDual.GZ.gamma q).Path → k) (hx : homogeneous (-1) x) :
    (Canonical.presentation R ((Standard.C R M).data k)).E.symm
      (F.f.f ((chart (k:=k) (q:=Γq)).values.symm (E.d x))) = 0 := by
  have hg : homogeneous (-1 + 1) (E.d x) := E.grade (-1) x hx
  have hn : (-1 : ℤ) + 1 = 0 := by decide
  rw [hn] at hg
  have h := originalRawChosenZeroArrayValue_read E F (degreeProjection 0 (E.d x))
  rw [extend_project 0 hg] at h
  exact h.symm.trans (originalRawChosenZeroArrayValue_boundary_zero E F x hx)

#print axioms originalRawChosenZeroArrayValue_boundary_zero
#print axioms originalRawChosenPCBoundaryValue_zero
end HigherReconstruction.FiniteQuotient.Recognition
end

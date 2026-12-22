import HigherReconstruction.HR67GZOriginalHZeroFirstLengthCut
import HigherReconstruction.HR67OriginalRawChosenHZeroEquiv

/-! Pull the literal first length cut back along the H⁰ equivalence
induced by the same original F. The target is the original End ring,
with no claim yet that the kernel is its radical square. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Λ" => Module.End R (R × M)
local notation "X" => (C R M).data k
local notation "len₀" => (pathLength (q:=PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R X)).data.Hom
  (Raw.forget (E.differential.pc none)).data)

def originalRawChosenFirstLengthCut : Λ →ₗ[k] JetQuotient.Jet len₀ k 1 :=
  (originalNativeHZero_firstLengthCut E W normal rev timeRows).comp
    (originalRawChosenHZeroEquiv E F).symm.toLinearMap

theorem originalRawChosenFirstLengthCut_class (z : (whole (nativeGZSourcePC E)).Z 0) :
    originalRawChosenFirstLengthCut E W normal rev timeRows F
      ((Canonical.presentation R X).E.symm (F.f.f z.val)) =
        JetQuotient.cut len₀ 1 (degreeProjection 0 (chart.values z.val)) := by
  rw [← originalRawChosenHZeroEquiv_class E F z]
  change originalNativeHZero_firstLengthCut E W normal rev timeRows
    ((originalRawChosenHZeroEquiv E F).symm (originalRawChosenHZeroEquiv E F
      ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val))))) = _
  rw [LinearEquiv.symm_apply_apply,originalNativeHZero_firstLengthCut_mk]

#print axioms originalRawChosenFirstLengthCut_class
end HigherReconstruction.FiniteQuotient.Recognition
end

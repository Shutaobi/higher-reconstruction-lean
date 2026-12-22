import HigherReconstruction.HR67GZNativeHZeroEquiv
import HigherReconstruction.HR67OriginalLambdaHZeroEquiv
import HigherReconstruction.GZLiteralArrow

/-! The degree-zero linear equivalence induced by the actual already
chosen pre-deletion Raw F to the original End ring. It is not an
independent H⁰ equivalence chosen to fit the arrow labels. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Λ" => Module.End R (R × M)
local notation "X" => (C R M).data k
variable (F : (Raw.forget (Canonical.start R X)).data.Hom
  (Raw.forget (E.differential.pc none)).data)

def originalRawChosenHZeroChain : Chain (nativeGZSourcePC E) (originalLambdaPC R X) :=
  F.f

def originalRawChosenHZeroEquiv : HZero E ≃ₗ[k] Λ :=
  let f := originalRawChosenHZeroChain E F
  let g := (CompletedFiltration.wholeMap f).onH (0 : ℤ)
  let hg : Function.Bijective g := F.quasi 0
  (nativeGZHZeroEquiv E).symm.trans
    ((LinearEquiv.ofBijective g hg).trans (originalLambdaHZeroEquiv R X))

theorem originalRawChosenHZeroEquiv_class (z : (whole (nativeGZSourcePC E)).Z 0) :
    originalRawChosenHZeroEquiv E F
      ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val))) =
        (Canonical.presentation R X).E.symm (F.f.f z.val) := by
  let f := originalRawChosenHZeroChain E F
  let g := CompletedFiltration.wholeMap f
  have h :
      (nativeGZHZeroEquiv E).symm ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val))) =
        (Submodule.Quotient.mk z : (whole (nativeGZSourcePC E)).H 0) := by
    apply (nativeGZHZeroEquiv E).injective
    rw [LinearEquiv.apply_symm_apply, nativeGZHZeroEquiv_class]
  change originalLambdaHZeroEquiv R X (g.onH 0
    ((nativeGZHZeroEquiv E).symm ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val))))) = _
  calc
    _ = originalLambdaHZeroEquiv R X (Submodule.Quotient.mk (g.cycles 0 z)) :=
      congrArg (originalLambdaHZeroEquiv R X)
        ((congrArg (g.onH 0) h).trans (g.onH_mk 0 z))
    _ = _ := originalLambdaHZeroEquiv_class R X (g.cycles 0 z)

#print axioms originalRawChosenHZeroEquiv
#print axioms originalRawChosenHZeroEquiv_class
end HigherReconstruction.FiniteQuotient.Recognition
end

import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRawHZero

/-! The actual original canonical End representative of a full
degree-zero array in the marked input. This is the coefficient
needed by the first-arrow read of the single original path. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a} (P : OriginalSingleCurveHZeroInput a res D)

theorem canonicalChosenRaw_nativeZeroCycle_end_read
    (z : ZeroArray k (PCDual.GZ.gamma P.q)) :
    letI := residueFinite res
    (Canonical.presentation R ((Standard.C R M).data k)).E.symm
      (((wholeMap (canonicalChosenRaw a res P).f).cycles 0 (nativeGZZeroCycle P.E z)).val) =
        P.α ((boundariesZero P.E).mkQ z) := by
  letI := residueFinite res
  let F := canonicalChosenRaw a res P
  let x := nativeGZZeroCycle P.E z
  have hx : degreeProjection 0 (chart.values x.val) = z :=
    nativeGZZeroCycle_read P.E z
  have h := originalRawChosenHZeroEquiv_class P.E F x
  rw [hx] at h
  exact h.symm.trans (canonicalChosenRaw_hZero a res P ((boundariesZero P.E).mkQ z))

#print axioms canonicalChosenRaw_nativeZeroCycle_end_read
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end

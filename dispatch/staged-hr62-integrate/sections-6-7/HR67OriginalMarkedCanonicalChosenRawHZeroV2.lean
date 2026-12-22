import HigherReconstruction.HR67OriginalMarkedCanonicalChosenRaw
import HigherReconstruction.HR67OriginalRawChosenHZeroEquiv

/-! The H⁰ map of the same canonical Raw edge is exactly the α
already used to construct the original root-boundary marked model,
not a new isomorphism chosen after taking a first jet. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput

variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem canonicalChosenRaw_hZero_onNative (x : (whole (nativeGZSourcePC P.E)).H 0) :
    letI := residueFinite res
    originalRawChosenHZeroEquiv P.E (canonicalChosenRaw a res P) (nativeGZHZeroEquiv P.E x) =
      P.α (nativeGZHZeroEquiv P.E x) := by
  letI := residueFinite res
  let X := (Standard.C R M).data k
  let v : Option Unit → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  let H := nativeGZHZeroEquiv P.E
  have hmark : v none = X.e ∧ (∑ i, v i) = 1 := canonicalChosenRaw_free_total a D
  let g : (whole (nativeGZSourcePC P.E)).H 0 →ₗ[k] (whole (originalLambdaPC R X)).H 0 :=
    canonicalHZeroCoefficientArrow_zeroMap (e:=none) R X P.E v
      P.α P.cont P.marked hmark.1 hmark.2
  have hread : originalLambdaHZeroEquiv R X (g x) = P.α (H x) :=
    canonicalHZeroCoefficientArrow_onH_zero_read (e:=none) R X P.E v
      P.α P.cont P.marked hmark.1 hmark.2 x
  change originalLambdaHZeroEquiv R X (g (H.symm (H x))) = P.α (H x)
  exact (congrArg (fun y => originalLambdaHZeroEquiv R X (g y))
    (H.symm_apply_apply x)).trans hread

theorem canonicalChosenRaw_hZero (y : HZero P.E) :
    letI := residueFinite res
    originalRawChosenHZeroEquiv P.E (canonicalChosenRaw a res P) y = P.α y := by
  letI := residueFinite res
  let H := nativeGZHZeroEquiv P.E
  have h : H (H.symm y) = y := H.apply_symm_apply y
  let u : HZero P.E → Module.End R (R × M) :=
    originalRawChosenHZeroEquiv P.E (canonicalChosenRaw a res P)
  change u y = P.α y
  exact (congrArg u h.symm).trans
    ((canonicalChosenRaw_hZero_onNative a res P (H.symm y)).trans (congrArg P.α h))

#print axioms canonicalChosenRaw_hZero_onNative
#print axioms canonicalChosenRaw_hZero
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end

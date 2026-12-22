import HigherReconstruction.HR67OriginalNativeFirstVertexJet
import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue

/-! The actual chosen Raw F sends the literal native empty free
vertex to the actual free idempotent of the same original End ring.
This uses its vertex equation, not just its augmentation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "T" => (Dual k (Test k (Option Unit) (Letter (Option Unit) J) Γq))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)

theorem originalRawChosenZeroArrayValue_freeVertex :
    originalRawChosenZeroArrayValue E F (originalNativeZeroVertexCoeffs k Γq none) =
      (Standard.C R M).e := by
  let w : ZeroArray k Γq := originalNativeZeroVertexCoeffs k Γq none
  let v : T := vertex (k:=k) (q:=Γq) none
  let ct := chart (k:=k) (q:=Γq)
  let S := Canonical.start R ((Standard.C R M).data k)
  let P := Canonical.presentation R ((Standard.C R M).data k)
  have hw : extendLinear 0 w = ct.values v :=
    originalNativeZeroVertexCoeffs_extend k Γq none
  have hv : ct.values.symm (extendLinear 0 w) = v :=
    (congrArg ct.values.symm hw).trans (ct.values.symm_apply_apply v)
  have hF : F.f.f v = S.data.e := F.vertex
  have hP : P.E ((Standard.C R M).data k).e = S.data.e := P.vertex
  change originalRawChosenZeroArrayValue E F w = _
  calc
    _ = P.E.symm (F.f.f (ct.values.symm (extendLinear 0 w))) :=
      originalRawChosenZeroArrayValue_read E F w
    _ = P.E.symm (F.f.f v) := congrArg (fun z : T => P.E.symm (F.f.f z)) hv
    _ = P.E.symm (S.data.e) := congrArg P.E.symm hF
    _ = (Standard.C R M).e := by
      change P.E.symm (S.data.e) = ((Standard.C R M).data k).e
      exact P.E.injective ((P.E.apply_symm_apply _).trans hP.symm)

#print axioms originalRawChosenZeroArrayValue_freeVertex
end HigherReconstruction.FiniteQuotient.Recognition

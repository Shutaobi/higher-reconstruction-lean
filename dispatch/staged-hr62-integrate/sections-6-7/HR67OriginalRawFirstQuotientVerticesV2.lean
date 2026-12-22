import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67OriginalRawSingleCurveMarks
import HigherReconstruction.HR67OriginalNativeFirstVertexJet

/-! Both original idempotents through the actual first jet of one
supplied pre-deletion Raw weak arrow. This computes the quotient
section on that arrow's own q, not on another fixed presentation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

theorem originalRawChosenZeroArrayValue_allVertices (i : Option Unit) :
    originalRawChosenZeroArrayValue E F (originalNativeZeroVertexCoeffs k (PCDual.GZ.gamma q) i) =
      D.i (Pi.single i 1) := by
  rw [originalRawChosenZeroArrayValue_read, originalNativeZeroVertexCoeffs_extend,
    LinearEquiv.symm_apply_apply, originalRawSingleCurve_read_all_vertices D E F i]
  let C₀ := Canonical.presentation R ((Standard.C R M).data k)
  change C₀.E.symm (C₀.E (D.i (Pi.single i 1))) = D.i (Pi.single i 1)
  exact C₀.E.symm_apply_apply _

variable [Fintype J] (W : Series k J) (normal : Normal q W)
  (rev : ∀ j p, E.d (Literal.single (q:=q) (q.dst j) [PCDual.GZ.reverse j]) p = gradient q W j p)
  (timeRows : ∀ i p, E.d (Literal.single (q:=q) i [PCDual.GZ.time i]) p = bracket q k Finset.univ i p)

theorem originalRawChosenFirstLengthQuotientEquiv_vertex (i : Option Unit) :
    (originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
      (D.radicalSquareSection (Pi.single i 1)) :
      JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1) =
        originalNativeFirstVertexJet k (PCDual.GZ.gamma q) i := by
  let A := Module.End R (R × M)
  let π : A →ₐ[k] OriginalEndRadicalSquareJet R M := Ideal.Quotient.mkₐ k ((radical A)^2)
  let e := originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
  let u : A := D.i (Pi.single i (1 : k))
  let w := originalNativeZeroVertexCoeffs k (PCDual.GZ.gamma q) i
  let c := originalRawChosenFirstLengthCut E W normal rev timeRows F
  change (e (π u) : JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1) =
    originalNativeFirstVertexJet k (PCDual.GZ.gamma q) i
  calc
    _ = c u := originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F u
    _ = c (originalRawChosenZeroArrayValue E F w) :=
      congrArg c (originalRawChosenZeroArrayValue_allVertices D E F i).symm
    _ = JetQuotient.cut (pathLength (q:=PCDual.GZ.gamma q)) 1 w :=
      originalRawChosenFirstLengthCut_value E W normal rev timeRows F w
    _ = _ := rfl

#print axioms originalRawChosenZeroArrayValue_allVertices
#print axioms originalRawChosenFirstLengthQuotientEquiv_vertex
end HigherReconstruction.FiniteQuotient.Recognition
end

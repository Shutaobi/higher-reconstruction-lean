import HigherReconstruction.DiagonalBRTVGivenPerfChosenTwistSelectedProbePrimitive21
import HigherReconstruction.DiagonalBRTVFrozenPrintedCornerToLiteralEntryEnd31
import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! Apply the fixed original supported Perf comparison to the two actual
normalized fibre packets. The chosen twist comparison already compares the
all-false corners, which are the printed p₀ corners. The two endpoint
maps are the literal dg quasi-isomorphisms, not H⁰ comparisons. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']

theorem actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_named21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    (H : Hoch.Uniform.{u,u} k) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) := by
  let L : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation A e) :=
    Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Source.presentation A e)
      (Source.regular_fibre A nz) (Fintype.card I - 1)
      (Source.normalizedEquationCardPred31 A nz) hNamed
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hCW hStacks
  let M : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation B e') :=
    Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Source.presentation B e')
      (Source.regular_fibre B nz') (Fintype.card J - 1)
      (Source.normalizedEquationCardPred31 B nz') hNamed
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R') hCW' hStacks'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ :=
    actualCanonicalGivenPerf_chosenTwistSelectedProbePrimitive21 A B e e' nz nz' L M p H
  have h₀ : Zigzag (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra
      (B.normalized.blocks.frozenP031 B.normalized.chart.ad).algebra := h
  let l := Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 A)
    (frozenPrintedCornerToLiteralEntryEnd_quasi31 A)
  let r := Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 B)
    (frozenPrintedCornerToLiteralEntryEnd_quasi31 B)
  exact l.symm.trans (h₀.trans r)

#print axioms actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_named21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end

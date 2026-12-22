import HigherReconstruction.DiagonalBRTVGivenPerfFrozenPrintedLiteralPrimitiveEndsOfNamed21
import HigherReconstruction.DiagonalBRTVFrozenPrintedCornerToLiteralEntryEnd31
import HigherReconstruction.DiagonalSection31RecoveredFromLiteralPrimitive31

/-! The primitive factor used in Proposition 3.1 and the actual printed
p₀ entry of Proposition 2.5 are different models of the same corner. Use
the checked dg arrows on each side, not an equality of their labels or
a comparison on H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
universe u v w

section Primitive
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {D : Type v} [Fintype D]

theorem section31PrimitiveEnd_to_frozenPrintedLiteralEntry21 (A : Split k I D) :
    Zigzag A.normalized.literalPrimitiveDGEnd31 (frozenPrintedLiteralEntryEnd31 A) :=
  let iso := A.normalized.blocks.frozenP0_cornerIso31
    A.normalized.chart.hb A.normalized.chart.ad
  (Zigzag.right iso.arrow iso.quasi).trans
    (Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 A)
      (frozenPrintedCornerToLiteralEntryEnd_quasi31 A))

end Primitive

variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
  {R R' : Type u} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']

theorem actualGivenPerf_recoveredFromPrintedLiteralEnds21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported) (H : Hoch.Uniform.{u,u} k)
    (sq : A.normalized.o.isSome = true → ∃ a : k, a*a = -1)
    (sq' : B.normalized.o.isSome = true → ∃ a : k, a*a = -1) :
    A.normalized.Recovered B.normalized := by
  have z := actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_named21 A B e e' nz nz'
    hNamed hCW hCW' hStacks hStacks' p H
  have q : Zigzag A.normalized.literalPrimitiveDGEnd31 B.normalized.literalPrimitiveDGEnd31 :=
    (section31PrimitiveEnd_to_frozenPrintedLiteralEntry21 A).trans
      (z.trans (section31PrimitiveEnd_to_frozenPrintedLiteralEntry21 B).symm)
  exact A.normalized.recovered_from_literal_primitive_ends31 B.normalized sq sq' q

#print axioms section31PrimitiveEnd_to_frozenPrintedLiteralEntry21
#print axioms actualGivenPerf_recoveredFromPrintedLiteralEnds21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end

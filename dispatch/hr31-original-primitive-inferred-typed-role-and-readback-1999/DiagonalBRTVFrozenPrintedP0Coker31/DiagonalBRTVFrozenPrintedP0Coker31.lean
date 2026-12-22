import HigherReconstruction.DiagonalFrozenActualPrintedP0Split31
import HigherReconstruction.DiagonalBRTVFibreFoldClosedCokerArrow31
import HigherReconstruction.DiagonalBRTVOriginalPrimitiveProjectorPath31

/-! Apply the existing strict cokernel functor to the real all-E₁₁
degree-zero split, not to the vacuum all-E₂₂ representative.  These
ordinary maps require no dg zigzag on the older model. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)

abbrev frozenPrintedPrimitiveMF31 (A : Split k I D) :=
  A.normalized.blocks.frozenP0Object31 A.normalized.chart.hb

abbrev frozenPrintedPrimitiveSplit31 (A : Split k I D) :
    Retract (frozenPrintedPrimitiveMF31 A) (point A.normalized.chart.hb) :=
  A.normalized.blocks.frozenP0Split31 A.normalized.chart.hb

abbrev rawFrozenPrintedPartCoh31 : Coh R :=
  (Source.presentation A e).cokernel (frozenPrintedPrimitiveMF31 A)

abbrev rawFrozenPrintedWholeCoh31 : Coh R :=
  (Source.presentation A e).cokernel (point A.normalized.chart.hb)

def frozenPrintedP0IncR31 :
    (rawFrozenPrintedPartCoh31 e).M →ₗ[R] (rawFrozenPrintedWholeCoh31 e).M :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldClosedCokerMap31 r.inn r.di

def frozenPrintedP0RetR31 :
    (rawFrozenPrintedWholeCoh31 e).M →ₗ[R] (rawFrozenPrintedPartCoh31 e).M :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldClosedCokerMap31 r.out r.do'

def frozenPrintedP0ProjR31 :
    (rawFrozenPrintedWholeCoh31 e).M →ₗ[R] (rawFrozenPrintedWholeCoh31 e).M :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldClosedCokerMap31 r.proj
    (Piece.closed_product r.inn r.out r.di r.do' (zero_add (0 : ℤ)))

omit [IsLocalRing R] in
theorem frozenPrintedP0RetIncR31 :
    (frozenPrintedP0RetR31 e).comp (frozenPrintedP0IncR31 e) =
      (LinearMap.id : (rawFrozenPrintedPartCoh31 e).M →ₗ[R] (rawFrozenPrintedPartCoh31 e).M) :=
  (Source.presentation A e).foldClosedCokerMap31_retract (frozenPrintedPrimitiveSplit31 A)

omit [IsLocalRing R] in
theorem frozenPrintedP0ProjR31_comp :
    frozenPrintedP0ProjR31 e = (frozenPrintedP0IncR31 e).comp (frozenPrintedP0RetR31 e) :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldClosedCokerMap31_comp r.inn r.out r.di r.do'

#print axioms frozenPrintedPrimitiveSplit31
#print axioms frozenPrintedP0IncR31
#print axioms frozenPrintedP0RetR31
#print axioms frozenPrintedP0RetIncR31
#print axioms frozenPrintedP0ProjR31_comp
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end

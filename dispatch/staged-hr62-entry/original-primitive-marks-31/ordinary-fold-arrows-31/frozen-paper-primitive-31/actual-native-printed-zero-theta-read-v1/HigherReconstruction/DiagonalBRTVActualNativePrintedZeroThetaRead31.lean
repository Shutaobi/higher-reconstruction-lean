import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaR31

/-! The literal primitive split maps and the original PV comparison
on the raw whole cokernel are evaluated as native zero words.
The output is the fixed coherent Θ cycle in the actual SY model,
before applying any Hom lift or forming H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries BoundedCoh StalkBounded
open Axis.MatrixBar.FirstJet Source.Raw
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)

private theorem actualNativeOrdinaryStalkThetaCycle_read31 {M N : Coh R}
    (f : M.M →ₗ[R] N.M) :
    actualSYWordThetaCycle31 k hCW
      (show object M ⟶ object N from StalkComplex.morphism (M:=M) (N:=N) f) =
      actualSYCoherentCycle31 k (A:=M) (B:=N) f :=
  actualSYWordThetaCycle_same31 k hCW
    (show object M ⟶ object N from StalkComplex.morphism (M:=M) (N:=N) f)

variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation

def actualNativePrintedP0IncThetaRead31 :=
  actualNativeOrdinaryStalkThetaCycle_read31 k hCW
    (M:=rawFrozenPrintedPartCoh31 e) (N:=rawFrozenPrintedWholeCoh31 e)
    (frozenPrintedP0IncR31 e)

def actualNativePrintedWholeAlphaThetaRead31 :=
  actualNativeOrdinaryStalkThetaCycle_read31 k hCW
    (M:=rawFrozenPrintedWholeCoh31 e) (N:=Coh.residue R)
    ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)

def actualNativePrintedP0RetThetaRead31 :=
  actualNativeOrdinaryStalkThetaCycle_read31 k hCW
    (M:=rawFrozenPrintedWholeCoh31 e) (N:=rawFrozenPrintedPartCoh31 e)
    (frozenPrintedP0RetR31 e)

#print axioms actualNativePrintedP0IncThetaRead31
#print axioms actualNativePrintedWholeAlphaThetaRead31
#print axioms actualNativePrintedP0RetThetaRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

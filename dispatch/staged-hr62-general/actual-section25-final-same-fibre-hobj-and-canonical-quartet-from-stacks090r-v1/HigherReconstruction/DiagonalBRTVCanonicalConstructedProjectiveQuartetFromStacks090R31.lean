import HigherReconstruction.DiagonalBRTVCanonicalConstructedProjectiveQuartetFromBaseDepth31
import HigherReconstruction.DiagonalBRTVNativeFibreBaseDepthStacks090R31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! The original normalized presentation and its chosen constructed
quotient. The only new input replacing base depth is the exact named
ambient F-first regular-list extension; the same quartet's hObj,
hOn, and hK are discharged by the already specified original-model
constructors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Fπ" => A.normalized.potential
local notation "Sπ" => Source.presentation A e

def canonicalConstructedProjectiveQuartetFromStacks090R31 (nz : A.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R) (F:=Fπ) (Sπ) := by
  let a : Affine (Fπ) := Source.regular_fibre A nz
  have hBase := actualNativeFibreBaseDepth_of_Stacks090R31 (Sπ) a (Fintype.card I - 1)
    (Source.normalizedEquationCardPred31 A nz) hStacks
  exact canonicalConstructedProjectiveQuartetFromBaseDepth31 A e nz hNamed hLift hCW hBase

#print axioms canonicalConstructedProjectiveQuartetFromStacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end

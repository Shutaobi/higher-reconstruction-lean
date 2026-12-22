import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaR31

/-! The printed inclusion followed by the original raw augmentation.
It is still an ordinary map, hence its native H⁰ class has the
actual zero-word Θ read. No entry-cokernel label is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries BoundedCoh BoundedQuotient StalkBounded
open Axis.MatrixBar.FirstJet Source.Raw
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Kₚ" => nativePerfectK31 R
local notation "P₀" => rawFrozenPrintedPartCoh31 e
local notation "C₀" => rawFrozenPrintedWholeCoh31 e
local notation "κ₀" => Coh.residue R
local notation "Q" => wordHZeroChainFunctor31 k (Kₚ)

def actualNativePrintedIAlphaR31 : (P₀).M →ₗ[R] (κ₀).M :=
  ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
    (frozenPrintedP0IncR31 e)

def actualNativePrintedIAlphaStalk31 : object (P₀) ⟶ object (κ₀) :=
  StalkComplex.morphism (M:=(P₀)) (N:=(κ₀)) (actualNativePrintedIAlphaR31 e)

def actualNativePrintedIAlphaHZero31 :
    (⟨object (P₀)⟩ : WordHZeroObj31 k (Kₚ)) ⟶ ⟨object (κ₀)⟩ :=
  (Q).map (actualNativePrintedIAlphaStalk31 e)

open BoundedSingularHom (CW73FirstDerivedHomInvariant31 cochain)
open DiagonalClasses (H)
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "Tθ" => actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k

theorem actualNativePrintedIAlphaHZeroRead31 :
    ((Tθ).map (actualNativePrintedIAlphaHZero31 k e) :
      H (cochain k (object (P₀)) (object (κ₀))) 0) =
    (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=(P₀)) (N:=(κ₀))
      (actualNativePrintedIAlphaR31 e) :=
  (actualSYWordNative_map_same31 k hCW (actualNativePrintedIAlphaStalk31 e)).trans
    (actualSYReferenceSingularity_fromMap31 k (A:=(P₀)) (B:=(κ₀))
      (actualNativePrintedIAlphaR31 e)).symm

#print axioms actualNativePrintedIAlphaHZeroRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

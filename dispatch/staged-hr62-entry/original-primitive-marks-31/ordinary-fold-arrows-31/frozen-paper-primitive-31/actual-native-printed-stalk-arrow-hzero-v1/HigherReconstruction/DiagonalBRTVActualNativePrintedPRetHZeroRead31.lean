import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31

/-! Read the actual ordinary printed retraction P_R on its raw
whole-to-primitive stalk labels. This is the zero-word factor qP_R,
not the retraction from the residue, which also needs α⁻¹. -/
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

def actualNativePrintedPRetStalk31 : object (C₀) ⟶ object (P₀) :=
  StalkComplex.morphism (M:=(C₀)) (N:=(P₀)) (frozenPrintedP0RetR31 e)

def actualNativePrintedPRetHZero31 :
    (⟨object (C₀)⟩ : WordHZeroObj31 k (Kₚ)) ⟶ ⟨object (P₀)⟩ :=
  (Q).map (actualNativePrintedPRetStalk31 e)

open BoundedSingularHom (CW73FirstDerivedHomInvariant31 cochain)
open DiagonalClasses (H)
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "Tθ" => actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k

theorem actualNativePrintedPRetHZeroRead31 :
    ((Tθ).map (actualNativePrintedPRetHZero31 k e) :
      H (cochain k (object (C₀)) (object (P₀))) 0) =
    (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=(C₀)) (N:=(P₀))
      (frozenPrintedP0RetR31 e) :=
  (actualSYWordNative_map_same31 k hCW (actualNativePrintedPRetStalk31 e)).trans
    (actualSYReferenceSingularity_fromMap31 k (A:=(C₀)) (B:=(P₀))
      (frozenPrintedP0RetR31 e)).symm

#print axioms actualNativePrintedPRetHZeroRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

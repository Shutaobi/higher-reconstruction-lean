import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorLengthStable21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayer21

/-! Descend the original separator through the original lower submodule.
This is the native map on the same length quotient as the original
differential; no coefficient-view comparison is used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

section NativeSubmoduleMap
variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]

private abbrev firstSeparatorNativeLayer21 (F : Submodule R A) (p : Submodule R F) : Type :=
  ↥F ⧸ p

private def firstSeparatorNativeMapQ21 (F : Submodule R A) (p : Submodule R F) (f : F →ₗ[R] F)
    (hf : p ≤ p.comap f) : firstSeparatorNativeLayer21 F p →ₗ[R] firstSeparatorNativeLayer21 F p :=
  p.mapQ p f hf

private theorem firstSeparatorNativeMapQ_mk21 (F : Submodule R A) (p : Submodule R F)
    (f : F →ₗ[R] F) (hf : p ≤ p.comap f) (x : F) :
    firstSeparatorNativeMapQ21 F p f hf (p.mkQ x) = p.mkQ (f x) := rfl

end NativeSubmoduleMap

variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem firstSeparatorLengthBelowStable21 (n : ℕ) :
    normalizedCobLengthBelowInSucc21 k u n ≤ (normalizedCobLengthBelowInSucc21 k u n).comap
      (normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1)) := by
  intro x hx
  change normalizedCobFirstSeparatorOnQ21 k u x.val ∈ normalizedCobLengthAtMost21 k u n
  exact normalizedCobFirstSeparatorOnQ_length21 u n
    (show x.val ∈ normalizedCobLengthAtMost21 k u n from hx)

def normalizedCobLengthLayerFirstSeparatorNative21 (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobLengthLayer21 k u n :=
  firstSeparatorNativeMapQ21 (R:=k) (A:=NormalizedBlockAlgebra21 k u)
    (normalizedCobLengthAtMost21 k u (n+1)) (normalizedCobLengthBelowInSucc21 k u n)
    (normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1))
    (firstSeparatorLengthBelowStable21 (k:=k) u n)

theorem normalizedCobLengthLayerFirstSeparatorNative_mk21 (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n (normalizedCobLengthLayerMk21 k u n x) =
      normalizedCobLengthLayerMk21 k u n (normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1) x) := rfl

#print axioms firstSeparatorNativeMapQ_mk21
#print axioms firstSeparatorLengthBelowStable21
#print axioms normalizedCobLengthLayerFirstSeparatorNative_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

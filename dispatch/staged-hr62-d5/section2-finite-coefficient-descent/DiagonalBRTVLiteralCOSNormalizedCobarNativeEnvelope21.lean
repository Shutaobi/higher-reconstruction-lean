import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalEtaAtom21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaQuasiNative21

/-! The original one-object Envelope on the actual normalized cobar,
with the checked eta and the literal native strict factor. This does
not construct a many-object unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {m : Ops k (Sigma J)}

def normalizedCobNativeEnvelope21 (j : J 0)
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    Envelope (⟨0,j⟩ : Sigma J) m st where
  Q := normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st
  η := normalizedCobEta21 (⟨0,j⟩ : Sigma J) st
  quasi := normalizedCobEta_quasi_native21 (⟨0,j⟩ : Sigma J) st
  factor := by
    intro Y B Z f T
    exact ⟨nativeBlockEvalMorphism21 Z j T st,
      nativeBlockEvalMorphism_etaAtom_put21 Z j T st⟩

#print axioms normalizedCobNativeEnvelope21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

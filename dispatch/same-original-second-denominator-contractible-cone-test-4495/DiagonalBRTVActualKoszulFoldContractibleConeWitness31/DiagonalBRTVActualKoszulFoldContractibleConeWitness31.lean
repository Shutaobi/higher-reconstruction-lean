import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiGradedInverse31

/-! Extract the genuine signed Fold inverse from any contraction of the
actual native cone. No use of acyclicity of its ordinary K complex is
made: this is also the second-quotient denominator test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
set_option maxRecDepth 4300

theorem foldActualNativeContractibleCone_gradedWitness31 (f : A ⟶ B)
    (G : Module.End (P k I) (foldTotalCarrier31 (nativeKoszulCone31 f)))
    (hG : foldTotalCurved31 (nativeKoszulCone31 f) * G + G * foldTotalCurved31 (nativeKoszulCone31 f) = 1) :
    Nonempty (ActualFoldNativeQuasiInverse31 f) := by
  let C := nativeKoszulCone31 f
  let H := foldTotalOddPart31 C G
  let e := foldKoszulConeProductIso31 f
  let Z := foldTransportContraction31 e H
  have hz := foldTransportContraction_eq31 e (foldTotalCurved31 C)
    (foldUpperConeOperator31 (foldTotalCurved31 A) (foldTotalCurved31 B) (foldTotalMap31 f))
    (foldKoszulConeOut_curved31 f) H (foldTotalOddPart_contract31 C G hG)
  have h₀ : e.toLinearMap.comp (foldParityProject31 C 0) =
      ((foldParityProject31 B 0).prodMap (foldParityProject31 A 1)).comp e.toLinearMap :=
    foldKoszulConeOut_parity31 f 0 1 (by decide)
  have h₁ : e.toLinearMap.comp (foldParityProject31 C 1) =
      ((foldParityProject31 B 1).prodMap (foldParityProject31 A 0)).comp e.toLinearMap :=
    foldKoszulConeOut_parity31 f 1 0 (by decide)
  obtain ⟨u₀,u₁⟩ := foldTotalOddPart_swaps31 C G
  obtain ⟨v₀,b₀,a₁⟩ := foldUpperInverse_projected31 Z
    (foldParityProject31 B 0) (foldParityProject31 B 1)
    (foldParityProject31 A 1) (foldParityProject31 A 0)
    (foldTransportContraction_swaps31 e H _ _ _ _ h₀ h₁ u₀)
  obtain ⟨v₁,b₁,a₀⟩ := foldUpperInverse_projected31 Z
    (foldParityProject31 B 1) (foldParityProject31 B 0)
    (foldParityProject31 A 0) (foldParityProject31 A 1)
    (foldTransportContraction_swaps31 e H _ _ _ _ h₁ h₀ u₁)
  exact ⟨{
    v := foldUpperClosedInverse31 Z
    b := foldUpperHomotopyB31 Z
    a := foldUpperHomotopyA31 Z
    closed := foldUpperClosedInverse_closed31 _ _ _ _ hz
    left := foldUpperClosedInverse_left31 _ _ _ _ hz
    right := foldUpperClosedInverse_right31 _ _ _ _ hz
    v₀ := v₀, v₁ := v₁
    b₀ := b₀, b₁ := b₁
    a₀ := a₀, a₁ := a₁ }⟩

#print axioms foldActualNativeContractibleCone_gradedWitness31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end

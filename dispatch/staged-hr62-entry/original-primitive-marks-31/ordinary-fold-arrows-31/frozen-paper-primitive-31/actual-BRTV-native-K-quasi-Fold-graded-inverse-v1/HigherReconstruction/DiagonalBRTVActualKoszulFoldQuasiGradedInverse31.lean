import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiTotalInverse31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldOddTotalContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProductParity31
import HigherReconstruction.DiagonalBRTVFoldUpperConeInverseParity31

/-! The actual cone contraction yields the original same-arrow closed
inverse with its intrinsic even degree and two *odd* homotopies. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

structure ActualFoldNativeQuasiInverse31 where
  v : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 A
  b : Module.End (P k I) (foldTotalCarrier31 B)
  a : Module.End (P k I) (foldTotalCarrier31 A)
  closed : (foldTotalCurved31 A).comp v = v.comp (foldTotalCurved31 B)
  left : foldTotalCurved31 B * b + b * foldTotalCurved31 B = 1 - (foldTotalMap31 f).comp v
  right : foldTotalCurved31 A * a + a * foldTotalCurved31 A = 1 - v.comp (foldTotalMap31 f)
  v₀ : (foldParityProject31 A 0).comp v = v.comp (foldParityProject31 B 0)
  v₁ : (foldParityProject31 A 1).comp v = v.comp (foldParityProject31 B 1)
  b₀ : (foldParityProject31 B 1).comp b = b.comp (foldParityProject31 B 0)
  b₁ : (foldParityProject31 B 0).comp b = b.comp (foldParityProject31 B 1)
  a₀ : (foldParityProject31 A 1).comp a = a.comp (foldParityProject31 A 0)
  a₁ : (foldParityProject31 A 0).comp a = a.comp (foldParityProject31 A 1)

theorem foldActualNativeQuasi_gradedWitness31
    (hpA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hpB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) (hf : quasi31 F f) :
    Nonempty (ActualFoldNativeQuasiInverse31 f) := by
  let C := nativeKoszulCone31 f
  obtain ⟨G,hG⟩ := foldActualCurvedContraction31 C (foldNativeConeIsAcyclic31 f hf)
    (foldNativeConeIsProjective31 f hpA hpB)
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

#print axioms foldActualNativeQuasi_gradedWitness31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end

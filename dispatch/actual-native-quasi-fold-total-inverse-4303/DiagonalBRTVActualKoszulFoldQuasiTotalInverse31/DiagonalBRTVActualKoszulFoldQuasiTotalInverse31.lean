import HigherReconstruction.DiagonalBRTVActualKoszulFoldCurvedContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProductIso31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProductCurved31
import HigherReconstruction.DiagonalBRTVFoldContractionTransport31

/-! The exact native K quasimap between bounded termwise projectives
has its actual Fold cone contractible in the signed product coordinates.
The extracted inverse below is still on the total carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldNativeConeIsProjective31
    (hpA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hpB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) :
    ∀ i, Module.Projective (P k I) ((nativeKoszulCone31 f).base.cochain.X i) := by
  intro i
  change Module.Projective (P k I) (B.base.cochain.X i × A.base.cochain.X (i+1))
  letI := hpB i
  letI := hpA (i+1)
  infer_instance

theorem foldNativeConeIsAcyclic31 (hf : quasi31 F f) :
    Acyclic (nativeKoszulCone31 f).base.cochain := by
  change Acyclic (chainCone31 (show A.base ⟶ B.base from f.val)).cochain
  exact (chainCone31_acyclic_iff f.val).mpr hf

theorem foldActualNativeQuasi_upperContract31
    (hpA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hpB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) (hf : quasi31 F f) :
    ∃ H : Module.End (P k I) (foldTotalCarrier31 B × foldTotalCarrier31 A),
      foldUpperConeOperator31 (foldTotalCurved31 A) (foldTotalCurved31 B) (foldTotalMap31 f) * H +
        H * foldUpperConeOperator31 (foldTotalCurved31 A) (foldTotalCurved31 B) (foldTotalMap31 f) = 1 := by
  obtain ⟨G,hG⟩ := foldActualCurvedContraction31 (nativeKoszulCone31 f)
    (foldNativeConeIsAcyclic31 f hf) (foldNativeConeIsProjective31 f hpA hpB)
  exact ⟨_,foldTransportContraction_eq31 (foldKoszulConeProductIso31 f) _ _
    (foldKoszulConeOut_curved31 f) G hG⟩

theorem foldActualNativeQuasi_totalInverse31
    (hpA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hpB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) (hf : quasi31 F f) :
    ∃ v : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 A,
      ∃ hB : Module.End (P k I) (foldTotalCarrier31 B),
      ∃ hA : Module.End (P k I) (foldTotalCarrier31 A),
        (foldTotalCurved31 A).comp v = v.comp (foldTotalCurved31 B) ∧
          foldTotalCurved31 B * hB + hB * foldTotalCurved31 B = 1 - (foldTotalMap31 f).comp v ∧
          foldTotalCurved31 A * hA + hA * foldTotalCurved31 A = 1 - v.comp (foldTotalMap31 f) := by
  obtain ⟨H,hH⟩ := foldActualNativeQuasi_upperContract31 f hpA hpB hf
  refine ⟨foldUpperClosedInverse31 H,foldUpperHomotopyB31 H,foldUpperHomotopyA31 H,?_,?_,?_⟩
  · exact foldUpperClosedInverse_closed31 _ _ _ _ hH
  · exact foldUpperClosedInverse_left31 _ _ _ _ hH
  · exact foldUpperClosedInverse_right31 _ _ _ _ hH

#print axioms foldNativeConeIsProjective31
#print axioms foldNativeConeIsAcyclic31
#print axioms foldActualNativeQuasi_upperContract31
#print axioms foldActualNativeQuasi_totalInverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end

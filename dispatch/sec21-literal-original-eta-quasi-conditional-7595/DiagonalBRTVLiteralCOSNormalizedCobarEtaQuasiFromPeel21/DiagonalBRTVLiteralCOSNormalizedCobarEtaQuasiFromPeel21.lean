import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaCyclesSurj21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaBoundaryInjective21

/-! The checked original eta cycle and boundary criteria are the lift
and detect fields of the existing native quasi condition. Only the
literal original one-step peel remains as an explicit input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobEta_quasi_ofPeel21 (st : StrictMinimal (susp J) u m)
    (peel : ∀ i : ℤ, normalizedCobSingleGradedLengthPeel21 u st i) :
    DiagonalTower.Quasi (normalizedCobEta21 u st) := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,b,hb⟩ :=
      normalizedCobEta_cycles_modBoundary_surj21 u st (n+1) (peel (n+1)) y hy
    let w : normalizedCobIntegralPiece21 k u n :=
      ⟨b.val,by simpa only [add_sub_cancel_right] using b.property⟩
    refine ⟨x,hx,w,?_⟩
    apply Subtype.ext
    have hw : ((normalizedCobGradedCochain21 u st).d n w).val =
        normalizedCobDifferential21 u st b.val :=
      normalizedCobGradedCochain_read21 u st n w
    change ((normalizedCobEta21 u st).app (n+1) x).val +
      ((normalizedCobGradedCochain21 u st).d n w).val = y.val
    rw [hw,← hb]
    abel
  · intro n x _ h
    obtain ⟨w,hw⟩ := h
    let b : normalizedCobIntegralPiece21 k u ((n+1)-1) :=
      ⟨w.val,by simpa only [add_sub_cancel_right] using w.property⟩
    have hv : ((normalizedCobEta21 u st).app (n+1) x).val =
        ((normalizedCobGradedCochain21 u st).d n w).val :=
      (congrArg (fun a : normalizedCobIntegralPiece21 k u (n+1) => a.val) hw).symm
    have hd : ((normalizedCobEta21 u st).app (n+1) x).val =
        normalizedCobDifferential21 u st b.val :=
      hv.trans (normalizedCobGradedCochain_read21 u st n w)
    have hz : x = 0 :=
      normalizedCobEta_boundary_forces_zero21 u st (n+1) (peel ((n+1)-1)) x b hd
    refine ⟨0,?_⟩
    rw [map_zero,hz]

#print axioms normalizedCobEta_quasi_ofPeel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

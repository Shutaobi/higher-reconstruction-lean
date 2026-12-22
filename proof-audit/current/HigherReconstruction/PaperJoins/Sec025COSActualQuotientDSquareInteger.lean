import HigherReconstruction.PaperJoins.Sec025COSDJClateAfterFormalCearly
import HigherReconstruction.PaperJoins.Sec025COSFixedHomIntegerProducer
import HigherReconstruction.PaperJoins.Sec025COSActualFixedHomSquare
/-! Insert after the formal Clate module (or use its exact import) and
import HigherReconstruction.PaperJoins.Sec025COSFixedHomIntegerProducer and
HigherReconstruction.PaperJoins.Sec025COSActualFixedHomSquare.
The degree-n space is the image of the original degree-n slice in the
chosen object's quotient. No choice of a lift homogeneous in other degrees
is required, and this does not yet assert direct-sum decomposition. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift

theorem actual_original_dg_quotient_slices21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) (i t : O) :
    let E := Macro H i t →₀ k
    let K := unitSpan W i t
    let B := bareLinear (H:=H) k (originalCOSDegreeLabel21 g) i t
    let M := fun w => Finsupp.mapDomain (originalCOSDegreeLabel21 g)
      (m (w.map (originalCOSDegreeLabel21 g).symm))
    ∃ (D : E →ₗ[k] E) (q : (E ⧸ K) →ₗ[k] (E ⧸ K)),
      (∀ z, B (D z)=rawCobDifferential21 M (B z)) ∧
      (∀ z, q (K.mkQ z)=K.mkQ (D z)) ∧
      q.comp q=0 ∧ ∀ (n : ℤ) (z : E ⧸ K),
        z ∈ (originalSourceIntSlice21 (H:=H) k g i t n).map K.mkQ →
        q z ∈ (originalSourceIntSlice21 (H:=H) k g i t (n+1)).map K.mkQ := by
  let E := Macro H i t →₀ k
  let K := unitSpan W i t
  obtain ⟨D,hD,_,q,hq,_⟩ := actual_originalUnitSpan_differential_descends21 W i t
  refine ⟨D,q,hD,hq,?_,?_⟩
  · have hsq := actual_selected_fixedHom_square_of_read21 W i t D hD
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := K.mkQ_surjective z
    change q (q (K.mkQ x)) = 0
    calc
      q (q (K.mkQ x)) = K.mkQ (D (D x)) := (congrArg q (hq x)).trans (hq (D x))
      _ = K.mkQ 0 := congrArg K.mkQ (LinearMap.congr_fun hsq x)
      _ = 0 := map_zero _
  · intro n z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨D x,actual_fixedHom_d_integer_of_read21 W i t D hD n x hx,(hq x).symm⟩

#print axioms actual_original_dg_quotient_slices21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

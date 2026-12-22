import HigherReconstruction.PaperJoins.Sec025COSOriginalRawSquareTransport
import HigherReconstruction.PaperJoins.Sec025COSBareLinearFixedHomInjective
/-! Append after the verified original bar reindex/square and the
fixed-Hom bareLinear injection; these two providers are the only imports
needed here. The reading hD is what originalHomDifferential_and_ideal_test21
constructs from the already certified native all-word range. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift COSLift.SelectedBarTransport21

theorem actual_selected_fixedHom_square_of_read21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) (i t : O) (D : (Macro H i t →₀ k) →ₗ[k] (Macro H i t →₀ k))
    (hD : ∀ x, bareLinear k (originalCOSDegreeLabel21 g) i t (D x)=
      rawCobDifferential21 (fun w => Finsupp.mapDomain (originalCOSDegreeLabel21 g)
        (m (w.map (originalCOSDegreeLabel21 g).symm)))
        (bareLinear k (originalCOSDegreeLabel21 g) i t x)) : D.comp D=0 := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun l => Finsupp.mapDomain e (m (l.map e.symm))
  let B := bareLinear (H:=H) k e i t
  let d := rawCobDifferential21 M
  have rd (x : Macro H i t →₀ k) : B (D x)=d (B x) := hD x
  have injective : Function.Injective B := bareLinear_injective_at_fixed_Hom21 (H:=H) e i t
  apply LinearMap.ext
  intro x
  change D (D x)=0
  apply injective
  calc
    B (D (D x))=d (B (D x)) := rd (D x)
    _=d (d (B x)) := congrArg d (rd x)
    _=0 := rawCobDifferential_square_apply21 M (original_W_reindexed_minimal21 W) (B x)
    _=B 0 := (map_zero B).symm

#print axioms actual_selected_fixedHom_square_of_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

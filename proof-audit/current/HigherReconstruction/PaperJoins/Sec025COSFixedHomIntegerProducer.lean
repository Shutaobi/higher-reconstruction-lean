import HigherReconstruction.PaperJoins.Sec025COSOriginalDifferentialIntegerAll
import HigherReconstruction.PaperJoins.Sec025COSOriginalRawSquareTransport

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift COSLift.SelectedBarTransport21

variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- The actual raw differential has a unique preimage in the original fixed Hom,
and that preimage is in degree n+1. No stability premise about the unit ideal. -/
theorem actual_fixedHom_d_preimage_integer21 (W : Objectwise H g u m) (i t : O) (n : ℤ)
    (x : Macro H i t →₀ k) (hx : x ∈ originalSourceIntSlice21 (H:=H) k g i t n) :
    let e := originalCOSDegreeLabel21 g
    let M := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    let B := bareLinear (H:=H) k e i t
    ∃! y : Macro H i t →₀ k, B y = rawCobDifferential21 M (B x) ∧
      y ∈ originalSourceIntSlice21 (H:=H) k g i t (n+1) := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let B := bareLinear (H:=H) k e i t
  let d := rawCobDifferential21 M
  change ∃! y : Macro H i t →₀ k, B y = d (B x) ∧
    y ∈ originalSourceIntSlice21 (H:=H) k g i t (n+1)
  have hdeg (a : A) : susp J (e a)=g a := by change g a+1-1=g a; omega
  have hm : ContactDescent.Small.Minimal (susp J) M := original_W_reindexed_minimal21 W
  have ran : d (B x) ∈ LinearMap.range B := actual_d_preserves_originalHom21 W i t x
  obtain ⟨y,hy⟩ := ran
  refine ⟨y,⟨hy,?_⟩,?_⟩
  · apply (actual_fixedHom_integer_iff_packed21 e g i t (n+1) y).mpr
    change packedBlockWords21 k e (B y) ∈ _
    rw [hy]
    exact actual_packed_d_all_original_integer_slice21 e g hdeg M hm n x hx
  · intro z hz
    exact (bareLinear_injective_at_fixed_Hom21 (H:=H) e i t) (hz.1.trans hy.symm)

/-- Any fixed-Hom differential with the actual raw read must raise the genuine
integer degree. In particular this applies to the unique map of component 07. -/
theorem actual_fixedHom_d_integer_of_read21 (W : Objectwise H g u m) (i t : O)
    (D : (Macro H i t →₀ k) →ₗ[k] (Macro H i t →₀ k))
    (hD : ∀ x, bareLinear k (originalCOSDegreeLabel21 g) i t (D x) =
      rawCobDifferential21 (fun w => Finsupp.mapDomain (originalCOSDegreeLabel21 g)
        (m (w.map (originalCOSDegreeLabel21 g).symm))) (bareLinear k (originalCOSDegreeLabel21 g) i t x))
    (n : ℤ) (x : Macro H i t →₀ k) (hx : x ∈ originalSourceIntSlice21 (H:=H) k g i t n) :
    D x ∈ originalSourceIntSlice21 (H:=H) k g i t (n+1) := by
  obtain ⟨y,hy,_⟩ := actual_fixedHom_d_preimage_integer21 W i t n x hx
  have ey : D x = y := (bareLinear_injective_at_fixed_Hom21 (H:=H) (originalCOSDegreeLabel21 g) i t)
    ((hD x).trans hy.1.symm)
  exact ey.symm ▸ hy.2

#print axioms actual_fixedHom_d_preimage_integer21
#print axioms actual_fixedHom_d_integer_of_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

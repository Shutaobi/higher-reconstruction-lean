import HigherReconstruction.PaperJoins.Sec025COSOriginalQuotientLeibniz

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def originalCobarLiftD21 (W : Objectwise H g u m) (i j : O) :
    (Macro H i j →₀ k) →ₗ[k] (Macro H i j →₀ k) :=
  (actual_original_dg_quotient_slices21 W i j).choose

def originalCobarQuotD21 (W : Objectwise H g u m) (i j : O) :
    ((Macro H i j →₀ k) ⧸ unitSpan W i j) →ₗ[k] ((Macro H i j →₀ k) ⧸ unitSpan W i j) :=
  (actual_original_dg_quotient_slices21 W i j).choose_spec.choose

/-- All four previously certified fields, now for explicit names D and q. -/
theorem originalCobarQuotD_certificate21 (W : Objectwise H g u m) (i j : O) :
    let K := unitSpan W i j
    let e := originalCOSDegreeLabel21 g
    let B := bareLinear (H:=H) k e i j
    let M := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    let D := originalCobarLiftD21 W i j
    let q := originalCobarQuotD21 W i j
    (∀ z, B (D z) = rawCobDifferential21 M (B z)) ∧
    (∀ z, q (K.mkQ z) = K.mkQ (D z)) ∧ q.comp q = 0 ∧
    ∀ n : ℤ, ∀ z, z ∈ (originalSourceIntSlice21 (H:=H) k g i j n).map K.mkQ →
      q z ∈ (originalSourceIntSlice21 (H:=H) k g i j (n+1)).map K.mkQ :=
  (actual_original_dg_quotient_slices21 W i j).choose_spec.choose_spec

/-- In contrast with the older existential statement, the Leibniz differential
is definitionally the very q in the raw/projection, degree and square certificate. -/
theorem originalCobarQuotD_signedPaste21 (W : Objectwise H g u m) :
    ∀ (i j t : O) (n : ℤ) (x : (Macro H i j →₀ k) ⧸ unitSpan W i j)
      (y : (Macro H j t →₀ k) ⧸ unitSpan W j t),
      x ∈ (originalSourceIntSlice21 (H:=H) k g i j n).map (unitSpan W i j).mkQ →
      originalCobarQuotD21 W i t (actualOriginalQuotPaste21 W i j t x y) =
        actualOriginalQuotPaste21 W i j t (originalCobarQuotD21 W i j x) y +
        koszulSign k n • actualOriginalQuotPaste21 W i j t x (originalCobarQuotD21 W j t y) := by
  classical
  let E := fun i j => Macro H i j →₀ k
  let K := fun i j => unitSpan W i j
  let J := fun p : ℤ => {a : A // g a=p-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let B := fun i j => bareLinear (H:=H) k e i j
  let d := rawCobDifferential21 M
  let D (i j : O) : E i j →ₗ[k] E i j := (actual_original_dg_quotient_slices21 W i j).choose
  let q (i j : O) : (E i j ⧸ K i j) →ₗ[k] (E i j ⧸ K i j) :=
    (actual_original_dg_quotient_slices21 W i j).choose_spec.choose
  have hD (i j : O) (x : E i j) : B i j (D i j x) = d (B i j x) :=
    (actual_original_dg_quotient_slices21 W i j).choose_spec.choose_spec.1 x
  have hq (i j : O) (x : E i j) : q i j ((K i j).mkQ x) = (K i j).mkQ (D i j x) :=
    (actual_original_dg_quotient_slices21 W i j).choose_spec.choose_spec.2.1 x
  intro i j t n x y hx
  change q i t (actualOriginalQuotPaste21 W i j t x y) =
    actualOriginalQuotPaste21 W i j t (q i j x) y +
    koszulSign k n • actualOriginalQuotPaste21 W i j t x (q j t y)
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := (K j t).mkQ_surjective y
  let F := actualPasteLinear21 k H i j t
  have hp (a : E i j) (b : E j t) : B i t (F a b) = B i j a * B j t b :=
    actualPasteLinear_bareRead21 e a b
  have sgn : rawCobParity21 k J (B i j a)=koszulSign k n • B i j a :=
    actual_original_bare_parity_integer21 i j n a ha
  have deriv : D i t (F a b)= F (D i j a) b + koszulSign k n • F a (D j t b) := by
    apply bareLinear_injective_at_fixed_Hom21 (H:=H) e i t
    change B i t (D i t (F a b))= B i t (F (D i j a) b + koszulSign k n • F a (D j t b))
    rw [hD,hp,rawCobDifferential_leibniz21,sgn,smul_mul_assoc,map_add,map_smul,hp,hp,hD,hD]
  rw [actualOriginalQuotPaste_mk21,hq,hq,hq,actualOriginalQuotPaste_mk21,actualOriginalQuotPaste_mk21]
  exact (congrArg (K i t).mkQ deriv).trans (by rw [map_add,map_smul])


#print axioms originalCobarQuotD_certificate21
#print axioms originalCobarQuotD_signedPaste21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

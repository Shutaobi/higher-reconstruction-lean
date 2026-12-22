import HigherReconstruction.PaperJoins.Sec025COSActualQuotientDSquareInteger
import HigherReconstruction.PaperJoins.Sec025COSOriginalQuotPasteUnitsAssoc

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- The parity automorphism on a genuine graded slice, including sums of macros
of that degree; the exponent is the *total* original integer degree. -/
theorem actual_original_bare_parity_integer21 (i j : O) (n : ℤ) (v : Macro H i j →₀ k)
    (hv : v ∈ originalSourceIntSlice21 (H:=H) k g i j n) :
    let J := fun p : ℤ => {a : A // g a=p-1}
    let e := originalCOSDegreeLabel21 g
    rawCobParity21 k J (bareLinear k e i j v)=koszulSign k n • bareLinear k e i j v := by
  classical
  let J := fun p : ℤ => {a : A // g a=p-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let B := bareCobOneBlock21 k (J:=J)
  let μ : List A → ℤ := fun b => degree g b+1
  let σ := rawCobParity21 k J
  have grd (b : List A) : degree (susp J) (b.map e)=degree g b := by
    induction b with
    | nil => rfl
    | cons a r ih =>
      change (g a+1-1) + degree (susp J) (r.map e) = g a + degree g r
      rw [ih]
      omega
  have all (bs : List (List A)) (ne : ∀ b ∈ bs, b ≠ []) :
      σ ((bs.map (fun b => B (b.map e))).prod) =
        koszulSign k (degree μ bs) • (bs.map (fun b => B (b.map e))).prod := by
    induction bs with
    | nil =>
      change σ 1 = koszulSign k 0 • 1
      rw [map_one, show koszulSign k (0 : ℤ) = 1 by simp [koszulSign], one_smul]
    | cons b bs ih =>
      have nb : b.map e ≠ [] := by simpa using ne b (by simp)
      have rep : B (b.map e)=bareBlock21 k ⟨b.map e,nb⟩ := by simp [B,bareCobOneBlock21,nb]
      have hb : σ (B (b.map e)) = koszulSign k (μ b) • B (b.map e) := by
        rw [rep]
        have h := rawCobParity_block21 (k:=k) (⟨b.map e,nb⟩ : NonemptyBlock21 J)
        rw [grd] at h
        exact h
      let z := (bs.map (fun b => B (b.map e))).prod
      have ht : σ z = koszulSign k (degree μ bs) • z :=
        ih (fun b hb => ne b (List.mem_cons_of_mem _ hb))
      change σ (B (b.map e) * z) = koszulSign k (μ b+degree μ bs) • (B (b.map e)*z)
      calc
        _ = (koszulSign k (μ b) * koszulSign k (degree μ bs)) • (B (b.map e)*z) := by
          rw [map_mul,hb,ht,smul_mul_assoc,mul_smul_comm,smul_smul]
        _ = _ := congrArg (fun c : k => c • (B (b.map e)*z))
          (koszulSign_add (k:=k) (μ b) (degree μ bs)).symm
  have zeta (P : Macro H i j) : σ (bareRead k e P) = koszulSign k (degree μ P.val) • bareRead k e P :=
    all P.val P.property.1
  have hv' : (↑v.support : Set (Macro H i j)) ⊆ {P | degree μ P.val=n} :=
    (Finsupp.mem_supported k _).mp hv
  let B₀ := bareLinear (H:=H) k e i j
  have read (P : Macro H i j) (c : k) : B₀ (Finsupp.single P c)=c • bareRead k e P :=
    Finsupp.linearCombination_single (v:=fun p : Macro H i j => bareRead k e p) k c P
  have dec : (∑ P ∈ v.support, Finsupp.single P (v P)) = v := Finsupp.sum_single v
  have im : B₀ v = ∑ P ∈ v.support, (v P) • bareRead k e P := by
    calc
      _ = ∑ P ∈ v.support, B₀ (Finsupp.single P (v P)) :=
        (congrArg B₀ dec.symm).trans (map_sum B₀ _ _)
      _ = _ := Finset.sum_congr rfl (fun P _ => read P _)
  change σ (B₀ v) = koszulSign k n • B₀ v
  rw [im,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [map_smul,zeta,hv' hP]
  exact smul_comm _ _ _

/-- These are the original quotient differentials with the already proved
raw-coordinate read. For each composable pair, the original graded Leibniz
rule is asserted on the *original quotient*. No Leibniz premise on q or D. -/
theorem actual_original_quotient_signed_paste21 (W : Objectwise H g u m) :
    let E := fun i j => Macro H i j →₀ k
    let K := fun i j => unitSpan W i j
    ∃ (q : ∀ i j, (E i j ⧸ K i j) →ₗ[k] (E i j ⧸ K i j)),
      (∀ i j, (q i j).comp (q i j) = 0) ∧
      ∀ (i j t : O) (n : ℤ) (x : E i j ⧸ K i j) (y : E j t ⧸ K j t),
        x ∈ (originalSourceIntSlice21 (H:=H) k g i j n).map (K i j).mkQ →
        q i t (actualOriginalQuotPaste21 W i j t x y) =
          actualOriginalQuotPaste21 W i j t (q i j x) y +
          koszulSign k n • actualOriginalQuotPaste21 W i j t x (q j t y) := by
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
  refine ⟨q,fun i j => (actual_original_dg_quotient_slices21 W i j).choose_spec.choose_spec.2.2.1,?_⟩
  intro i j t n x y hx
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

#print axioms actual_original_bare_parity_integer21
#print axioms actual_original_quotient_signed_paste21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

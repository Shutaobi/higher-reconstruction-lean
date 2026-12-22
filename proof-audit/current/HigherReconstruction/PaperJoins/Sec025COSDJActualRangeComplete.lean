import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeParityInduction21
import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient
import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo

/-! Support and target of a whole true raw insertion (not just each basis
coefficient) and of a true raw split on the original transferred Hom. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem supportLinear21 {E : Type} [AddCommMonoid E] [Module k E]
    (T : (A →₀ k) →ₗ[k] E) (S : Submodule k E) (x : A →₀ k)
    (h : ∀ a ∈ x.support, T (Finsupp.single a 1) ∈ S) : T x ∈ S := by
  classical
  have total : (∑ a ∈ x.support, Finsupp.single a (x a)) = x := Finsupp.sum_single x
  have image : T x = ∑ a ∈ x.support, T (Finsupp.single a (x a)) :=
    (congrArg T total.symm).trans (map_sum T _ _)
  rw [image]
  apply S.sum_mem
  intro a ha
  have co : Finsupp.single a (x a) = x a • Finsupp.single a (1:k) := by
    rw [Finsupp.smul_single']
    change Finsupp.single a (x a) = Finsupp.single a (x a*1)
    rw [mul_one]
  rw [co,map_smul]
  exact S.smul_mem _ (h a ha)

theorem actual_insertionSite_in_originalHom21 (W : Objectwise H g u m) {i l : O}
    {w L V R : List A} (hw : H.Path i l w) (site : (L,V,R) ∈ insertionSites w) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)) ∈
      LinearMap.range (bareLinear (H:=H) k e i l) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let B := bareCobOneBlock21 k (J:=J)
  let T : Letters k A →ₗ[k] RawBlockAlgebra21 k J :=
    (bareCobOneBlockLinear21 k).comp ((BarMarked.rightMul (word (k:=k) (R.map e))).comp
      ((BarMarked.leftMul (word (k:=k) (L.map e))).comp
        (letter.comp (Finsupp.lmapDomain k k (e : A → Sigma J)))))
  let S := LinearMap.range (bareLinear (H:=H) k e i l)
  have rd (v : Letters k A) : T v =
      bareCobOneBlockLinear21 k (word (L.map e) * letter (Finsupp.mapDomain e v) * word (R.map e)) :=
    rfl
  have all : H.Path i l (L++(V++R)) := by
    rw [←(mem_insertionSites.mp site).1] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨s,hL,hVR⟩ := cut all
  obtain ⟨t,hV,hR⟩ := cut hVR
  have eligible : T (m V) ∈ S := by
    apply supportLinear21 T S (m V)
    intro a ha
    obtain ⟨hs,ht⟩ := W.typed hV a ha
    have hp : H.Path i l (L++a::R) := path_join hL (.cons hs ht hR)
    let P := block (L++a::R) hp (by simp)
    have src : bareLinear k e i l (Finsupp.single P 1) = bareRead k e P :=
      (Finsupp.linearCombination_single (v:=fun p : Macro H i l => bareRead k e p) k 1 P).trans
        (one_smul _ _)
    have rb : bareRead k e P = B ((L++a::R).map e) := mul_one _
    have tar : T (Finsupp.single a 1) = B ((L++a::R).map e) := by
      rw [rd,Finsupp.mapDomain_single,letter_single,one_smul,←word_append,←word_append,
        bareCobOneBlockLinear_word21]
      apply congrArg B
      simp only [List.map_append,List.map_cons,List.append_assoc]
      rfl
    exact ⟨Finsupp.single P 1,src.trans (rb.trans tar.symm)⟩
  have back (v : List A) : (v.map e).map e.symm = v := by
    induction v with
    | nil => rfl
    | cons a v ih => simp only [List.map_cons,Equiv.symm_apply_apply,ih]
  have row : M (V.map e) = Finsupp.mapDomain e (m V) := by
    change Finsupp.mapDomain e (m ((V.map e).map e.symm)) = _
    rw [back]
  change bareCobOneBlockLinear21 k (koszulSign k (degree (susp J) (L.map e)) •
    (word (L.map e) * letter (M (V.map e)) * word (R.map e))) ∈ S
  rw [map_smul,row,← rd]
  exact S.smul_mem _ eligible

theorem actual_splitSite_in_originalHom21 {J : ℤ → Type} (e : A → Sigma J) {i l : O}
    {w L R : List A} (hw : H.Path i l w) (site : (L,R) ∈ splits w) :
    bareCobSplit21 k (L.map e) (R.map e) ∈ LinearMap.range (bareLinear (H:=H) k e i l) := by
  let S := LinearMap.range (bareLinear (H:=H) k e i l)
  let B := bareCobOneBlock21 k (J:=J)
  change _ ∈ S
  have z : B [] = 0 := by simp [B,bareCobOneBlock21]
  by_cases hn : L=[]
  · subst L
    rw [bareCobSplit21]
    change _ • (B [] * B (R.map e)) ∈ S
    rw [z,zero_mul,smul_zero]
    exact S.zero_mem
  by_cases hr : R=[]
  · subst R
    rw [bareCobSplit21]
    change _ • (B (L.map e) * B []) ∈ S
    rw [z,mul_zero,smul_zero]
    exact S.zero_mem
  have joined : H.Path i l (L++R) := (mem_splits.mp site).symm ▸ hw
  obtain ⟨s,pl,pr⟩ := cut joined
  let X := block L pl hn
  let Y := block R pr hr
  have hx : bareRead k e X = B (L.map e) := mul_one _
  have hy : bareRead k e Y = B (R.map e) := mul_one _
  rw [bareCobSplit21]
  apply S.smul_mem
  refine ⟨Finsupp.single (paste X Y) 1,?_⟩
  have bas : bareLinear k e i l (Finsupp.single (paste X Y) 1) = bareRead k e (paste X Y) :=
    (Finsupp.linearCombination_single (v:=fun p : Macro H i l => bareRead k e p) k 1 (paste X Y)).trans
      (one_smul _ _)
  change _ = B (L.map e) * B (R.map e)
  rw [bas,bareRead_paste,hx,hy]

#print axioms actual_insertionSite_in_originalHom21
#print axioms actual_splitSite_in_originalHom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! Suffix to actual_insertionSite_in_originalHom21 and actual_splitSite_in_originalHom21.
Import the original RawCobarFreeParityInduction21 before the first namespace as well.
The proof sums the original lists; there is no assumed all-word range premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem listMapSumRange21 {C E : Type} [AddCommMonoid E] [Module k E]
    (S : Submodule k E) (p : List C) (f : C → E) (h : ∀ z ∈ p, f z ∈ S) : (p.map f).sum ∈ S := by
  induction p with
  | nil => exact S.zero_mem
  | cons a p ih => exact S.add_mem (h a (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem mappedBack21 {C B : Type} (e : C ≃ B) (w : List C) : (w.map e).map e.symm = w := by
  induction w with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons,Equiv.symm_apply_apply,ih]

theorem actual_wholeBlock_d_in_originalHom21 (W : Objectwise H g u m)
    {i l : O} {w : List A} (hw : H.Path i l w) (nw : w ≠ []) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareCobOneBlock21 k (w.map e)) ∈
      LinearMap.range (bareLinear (H:=H) k e i l) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let S := LinearMap.range (bareLinear (H:=H) k e i l)
  have round (v : List (Sigma J)) : (v.map e.symm).map e = v := by
    induction v with
    | nil => rfl
    | cons a v ih => simp only [List.map_cons,Equiv.apply_symm_apply,ih]
  have nm : w.map e ≠ [] := by simpa using nw
  have rep : bareCobOneBlock21 k (w.map e) = bareBlock21 k ⟨w.map e,nm⟩ := by
    simp [bareCobOneBlock21,nm]
  have ins : bareCobOneBlockLinear21 k (insertionBar (susp J) M (word (w.map e))) ∈ S := by
    rw [insertionBar_word,map_list_sum,List.map_map]
    apply listMapSumRange21
    rintro ⟨L,V,R⟩ h
    change bareCobOneBlockLinear21 k (insertAt (susp J) M (L,V,R)) ∈ S
    obtain ⟨hl,nn⟩ := mem_insertionSites.mp h
    have eq : L.map e.symm ++ V.map e.symm ++ R.map e.symm = w := by
      simpa only [List.map_append,mappedBack21 e] using congrArg (List.map e.symm) hl
    have nv : V.map e.symm ≠ [] := by simpa using nn
    have og : (L.map e.symm,V.map e.symm,R.map e.symm) ∈ insertionSites w :=
      mem_insertionSites.mpr ⟨eq,nv⟩
    have ok := actual_insertionSite_in_originalHom21 W hw og
    change bareCobOneBlockLinear21 k
      (insertAt (susp J) M ((L.map e.symm).map e,(V.map e.symm).map e,(R.map e.symm).map e)) ∈ S at ok
    rw [round L,round V,round R] at ok
    exact ok
  have spl : ((splits (w.map e)).map (fun p => bareCobSplit21 k p.1 p.2)).sum ∈ S := by
    apply listMapSumRange21
    rintro ⟨L,R⟩ h
    have eq : L.map e.symm ++ R.map e.symm = w := by
      simpa only [List.map_append,mappedBack21 e] using congrArg (List.map e.symm) (mem_splits.mp h)
    have og : (L.map e.symm,R.map e.symm) ∈ splits w := mem_splits.mpr eq
    have ok := actual_splitSite_in_originalHom21 (k:=k) (e : A → Sigma J) hw og
    change bareCobSplit21 k ((L.map e.symm).map e) ((R.map e.symm).map e) ∈ S at ok
    rw [round L,round R] at ok
    exact ok
  change rawCobDifferential21 M (bareCobOneBlock21 k (w.map e)) ∈ S
  rw [rep,rawCobDifferential_block21]
  exact S.sub_mem ins spl

private theorem readSingle21 {J : ℤ → Type} (e : A → Sigma J) {i l : O}
    (p : Macro H i l) (c : k) : bareLinear k e i l (Finsupp.single p c) = c • bareRead k e p :=
  Finsupp.linearCombination_single (v:=fun p : Macro H i l => bareRead k e p) k c p

private theorem range_product_atom_left21 {J : ℤ → Type} (e : A → Sigma J) {i j l : O}
    (P : Macro H i j) {y : RawBlockAlgebra21 k J}
    (hy : y ∈ LinearMap.range (bareLinear (H:=H) k e j l)) :
    bareRead k e P * y ∈ LinearMap.range (bareLinear (H:=H) k e i l) := by
  let S := LinearMap.range (bareLinear (H:=H) k e i l)
  obtain ⟨v,rfl⟩ := hy
  change _ ∈ S
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,mul_zero]; exact S.zero_mem
  | add v w hv hw => rw [map_add,mul_add]; exact S.add_mem hv hw
  | single Q c =>
    rw [readSingle21,mul_smul_comm]
    apply S.smul_mem
    refine ⟨Finsupp.single (paste P Q) 1,?_⟩
    rw [readSingle21,one_smul,bareRead_paste]

private theorem range_product_atom_right21 {J : ℤ → Type} (e : A → Sigma J) {i j l : O}
    {x : RawBlockAlgebra21 k J} (hx : x ∈ LinearMap.range (bareLinear (H:=H) k e i j))
    (Q : Macro H j l) : x * bareRead k e Q ∈ LinearMap.range (bareLinear (H:=H) k e i l) := by
  let S := LinearMap.range (bareLinear (H:=H) k e i l)
  obtain ⟨v,rfl⟩ := hx
  change _ ∈ S
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,zero_mul]; exact S.zero_mem
  | add v w hv hw => rw [map_add,add_mul]; exact S.add_mem hv hw
  | single P c =>
    rw [readSingle21,smul_mul_assoc]
    apply S.smul_mem
    refine ⟨Finsupp.single (paste P Q) 1,?_⟩
    rw [readSingle21,one_smul,bareRead_paste]

theorem actual_d_preserves_originalHom21 (W : Objectwise H g u m) (i l : O)
    (v : Macro H i l →₀ k) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    rawCobDifferential21 M (bareLinear k e i l v) ∈ LinearMap.range (bareLinear (H:=H) k e i l) := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let B := bareCobOneBlock21 k (J:=J)
  let d := rawCobDifferential21 M
  have whole (bs : List (List A)) : ∀ {s t : O} (ne : ∀ b ∈ bs, b ≠ [])
      (_ : H.Path s t bs.flatten),
      d ((bs.map (fun b => B (b.map e))).prod) ∈ LinearMap.range (bareLinear (H:=H) k e s t) := by
    induction bs with
    | nil =>
      intro s t ne h
      change d 1 ∈ _
      have hz : d 1 = 0 := rawCobDifferential_one21 M
      rw [hz]
      exact Submodule.zero_mem _
    | cons b bs ih =>
      intro s t ne h
      have hb := ne b (by simp)
      have nr : ∀ w ∈ bs, w ≠ [] := fun w hw => ne w (List.mem_cons_of_mem _ hw)
      obtain ⟨j,hbpath,ht⟩ := cut (show H.Path s t (b ++ bs.flatten) from h)
      let X := block b hbpath hb
      let Y : Macro H j t := ⟨bs,nr,ht⟩
      have bx : bareRead k e X = B (b.map e) := mul_one _
      have he := actual_wholeBlock_d_in_originalHom21 W hbpath hb
      change d (B (b.map e)) ∈ LinearMap.range (bareLinear (H:=H) k e s j) at he
      have htail := ih nr ht
      change d (bareRead k e Y) ∈ _ at htail
      have hh : b.map e ≠ [] := by simpa using hb
      have rep : B (b.map e) = bareBlock21 k ⟨b.map e,hh⟩ := by simp [B,bareCobOneBlock21,hh]
      have par : rawCobParity21 k J (B (b.map e)) =
          koszulSign k (degree (susp J) (b.map e)+1) • bareRead k e X := by
        rw [bx,rep]
        exact rawCobParity_block21 _
      change rawCobDifferential21 M (B (b.map e)*bareRead k e Y) ∈ _
      rw [rawCobDifferential_leibniz21,par,smul_mul_assoc]
      exact Submodule.add_mem _ (range_product_atom_right21 e he Y)
        (Submodule.smul_mem _ _ (range_product_atom_left21 e X htail))
  change d (bareLinear k e i l v) ∈ LinearMap.range (bareLinear (H:=H) k e i l)
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add f h hf hh => rw [map_add,map_add]; exact Submodule.add_mem _ hf hh
  | single P c =>
    rw [readSingle21,map_smul]
    exact Submodule.smul_mem _ _ (whole P.val P.property.1 P.property.2)

#print axioms actual_wholeBlock_d_in_originalHom21
#print axioms actual_d_preserves_originalHom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
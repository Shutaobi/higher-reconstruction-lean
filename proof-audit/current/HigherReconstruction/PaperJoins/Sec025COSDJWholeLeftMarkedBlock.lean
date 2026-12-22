import HigherReconstruction.PaperJoins.Sec025COSDJAllDisjoint
import HigherReconstruction.PaperJoins.Sec025COSDJActualEndpointsArbitrary
import HigherReconstruction.PaperJoins.Sec025COSDJActualMarkedSiteExhaustion
import HigherReconstruction.PaperJoins.Sec025COSBareLinearFixedHomInjective
import HigherReconstruction.PaperJoins.Sec025COSDJActualRangeComplete

/-! ## Component 02: properMark21 -/
/-! Add after the same colored quotient. Non-exceptional *proper* split
terms from the native #6965 formula have a marked long block on one side. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actual_proper_split_mem_unitSpan21 (W : Objectwise H g u m) {x i l y j : O}
    (P : Macro H x i) (T : Macro H l y) {w L R : List A}
    (hw : H.Path i l w) (site : (L,R) ∈ splits w) (hL : L ≠ []) (hR : R ≠ [])
    (marked : (2 ≤ L.length ∧ u j ∈ L) ∨ (2 ≤ R.length ∧ u j ∈ R)) :
    ∃ s, ∃ p : H.Path i s L, ∃ q : H.Path s l R,
      Finsupp.single (paste (paste (paste P (block L p hL)) (block R q hR)) T)
        (-koszulSign k (degree g L)) ∈ unitSpan W x y := by
  have hw' : H.Path i l (L ++ R) := (mem_splits.mp site).symm ▸ hw
  obtain ⟨s,p,q⟩ := cut hw'
  let B := block L p hL
  let C := block R q hR
  let z := paste (paste (paste P B) C) T
  have one : Finsupp.single z (1 : k) ∈ unitSpan W x y := by
    rcases marked with ⟨long,hit⟩ | ⟨long,hit⟩
    · have e : z = paste (paste P B) (paste C T) :=
        Subtype.ext (List.append_assoc (P.val ++ [L]) [R] T.val)
      rw [e]
      exact Submodule.subset_span (Rel.marked (W:=W) i s P (paste C T) L p hL long j hit)
    · exact Submodule.subset_span (Rel.marked (W:=W) s l (paste P B) T R q hR long j hit)
  refine ⟨s,p,q,?_⟩
  have hz := (unitSpan W x y).smul_mem (-koszulSign k (degree g L)) one
  rw [Finsupp.smul_single'] at hz
  change Finsupp.single z ((-koszulSign k (degree g L)) * 1) ∈ unitSpan W x y at hz
  simpa only [mul_one] using hz

#print axioms actual_proper_split_mem_unitSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 10: wholeRowCoeffs -/
/-! Read an entire actual insertion site as the finite linear combination
of *original* letters, including its prefix sign. No support witness or
field change is assumed. The following client may apply Rel.marked termwise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped BigOperators

theorem actual_insertAt_original_finite_row21 {k A : Type} [Field k] (g : A → ℤ) (m : Ops k A)
    (L V R : List A) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)) =
      ∑ a ∈ (m V).support, (koszulSign k (degree g L)*m V a) •
        bareCobOneBlock21 k ((L++a::R).map e) := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let B := bareCobOneBlock21 k (J:=J)
  let T : Letters k A →ₗ[k] RawBlockAlgebra21 k J :=
    (bareCobOneBlockLinear21 k).comp ((BarMarked.rightMul (word (k:=k) (R.map e))).comp
      ((BarMarked.leftMul (word (k:=k) (L.map e))).comp
        (letter.comp (Finsupp.lmapDomain k k (e : A → Sigma J)))))
  have rd (v : Letters k A) : T v = bareCobOneBlockLinear21 k
      (word (L.map e) * letter (Finsupp.mapDomain e v) * word (R.map e)) := rfl
  have gr (w : List A) : degree (susp J) (w.map e) = degree g w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change (g a+1-1)+degree (susp J) (w.map e)=g a+degree g w
      rw [ih]
      omega
  have bk (w : List A) : (w.map e).map e.symm = w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [List.map_cons,Equiv.symm_apply_apply,ih]
  have row : M (V.map e) = Finsupp.mapDomain e (m V) := by
    change Finsupp.mapDomain e (m ((V.map e).map e.symm)) = _
    rw [bk]
  have atom (a : A) (c : k) : T (Finsupp.single a c) = c • B ((L++a::R).map e) := by
    rw [rd,Finsupp.mapDomain_single,letter_single,mul_smul_comm,smul_mul_assoc,map_smul,
      ←word_append,←word_append,bareCobOneBlockLinear_word21]
    apply congrArg (fun w => c • B w)
    simp only [List.map_append,List.map_cons,List.append_assoc]
    rfl
  have dec : (∑ a ∈ (m V).support, Finsupp.single a (m V a)) = m V := Finsupp.sum_single (m V)
  have total : T (m V) = ∑ a ∈ (m V).support, T (Finsupp.single a (m V a)) :=
    (congrArg T dec.symm).trans (map_sum T _ _)
  change bareCobOneBlockLinear21 k (koszulSign k (degree (susp J) (L.map e)) •
    (word (L.map e)*letter (M (V.map e))*word (R.map e))) = _
  rw [map_smul,row,←rd,gr,total,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [atom,smul_smul]

#print axioms actual_insertAt_original_finite_row21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

/-! ## Component 11: nonExceptionalRaw -/
/-! Suffix after the marked disjoint/proper site declarations and the exact
original-row coefficient expansion. No whole-relation containment premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actual_disjoint_whole_row_in_idealImage21 (W : Objectwise H g u m)
    {i l j : O} {w L V R : List A} (hw : H.Path i l w) (site : (L,V,R) ∈ insertionSites w)
    (hit : u j ∈ L ∨ u j ∈ R) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)) ∈
      (unitSpan W i l).map (bareLinear k e i l) := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let S := (unitSpan W i l).map (bareLinear k e i l)
  change bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)) ∈ S
  have all := actual_insertAt_original_finite_row21 g m L V R
  change bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)) = _ at all
  rw [all]
  apply S.sum_mem
  intro a ha
  obtain ⟨hp,hn,hz⟩ := actual_disjoint_insertion_mem_unitSpan21 W (empty H i) (empty H l) hw site hit a ha
  let X := block (L++a::R) hp hn
  let c := koszulSign k (degree g L)*m V a
  have ez : paste (paste (empty H i) X) (empty H l) = X :=
    Subtype.ext (List.append_nil X.val)
  change Finsupp.single (paste (paste (empty H i) X) (empty H l)) c ∈ unitSpan W i l at hz
  rw [ez] at hz
  refine ⟨Finsupp.single X c,hz,?_⟩
  have read : bareLinear k e i l (Finsupp.single X c) = c • bareRead k e X :=
    Finsupp.linearCombination_single (v:=fun Z : Macro H i l => bareRead k e Z) k c X
  exact read.trans (congrArg (fun z => c • z) (mul_one _))

theorem actual_signed_marked_split_in_idealImage21 (W : Objectwise H g u m)
    {i l j : O} {w L R : List A} (hw : H.Path i l w) (site : (L,R) ∈ splits w)
    (hn : L≠[]) (hr : R≠[]) (hit : (2≤L.length ∧ u j∈L) ∨ (2≤R.length ∧ u j∈R)) :
    let e := originalCOSDegreeLabel21 g;
    (-(bareCobSplit21 k (L.map e) (R.map e))) ∈ (unitSpan W i l).map (bareLinear k e i l) := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let B := bareCobOneBlock21 k (J:=J)
  obtain ⟨s,p,q,hz⟩ := actual_proper_split_mem_unitSpan21 W (empty H i) (empty H l) hw site hn hr hit
  let X := block L p hn
  let Y := block R q hr
  have ez : paste (paste (paste (empty H i) X) Y) (empty H l) = paste X Y :=
    Subtype.ext (List.append_nil (X.val++Y.val))
  let c := koszulSign k (degree g L)
  change Finsupp.single (paste (paste (paste (empty H i) X) Y) (empty H l)) (-c) ∈ unitSpan W i l at hz
  rw [ez] at hz
  change -bareCobSplit21 k (L.map e) (R.map e) ∈ _
  refine ⟨Finsupp.single (paste X Y) (-c),hz,?_⟩
  have gr (w : List A) : degree (susp J) (w.map e) = degree g w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change (g a+1-1)+degree (susp J) (w.map e)=g a+degree g w
      rw [ih]
      omega
  have exponent : degree (susp J) (L.map e)+1-1=degree g L := by have h := gr L; omega
  have hx : bareRead k e X=B (L.map e) := mul_one _
  have hy : bareRead k e Y=B (R.map e) := mul_one _
  have read : bareLinear k e i l (Finsupp.single (paste X Y) (-c)) = (-c) • bareRead k e (paste X Y) :=
    Finsupp.linearCombination_single (v:=fun Z : Macro H i l => bareRead k e Z) k (-c) (paste X Y)
  rw [read,bareRead_paste,hx,hy,bareCobSplit21,exponent,neg_smul]
  
#print axioms actual_disjoint_whole_row_in_idealImage21
#print axioms actual_signed_marked_split_in_idealImage21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 12: reindexLists -/
/-! Actual native differential sums reindexed by the O-colored
original alphabet. Multiplicities and order are preserved, even for
repeated marks; this is not merely a support bijection. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

private def mapTwoIndices21 {A B : Type} (f : A → B) (p : List A × List A) : List B × List B :=
  (p.1.map f,p.2.map f)

private def mapThreeIndices21 {A B : Type} (f : A → B) (p : ThreePieces A) : ThreePieces B :=
  (p.1.map f,p.2.1.map f,p.2.2.map f)

private theorem splitsOnMapped21 {A B : Type} (f : A → B) (w : List A) :
    splits (w.map f) = (splits w).map (mapTwoIndices21 f) := by
  induction w with
  | nil => rfl
  | cons a s ih =>
    change ([],f a::s.map f)::((splits (s.map f)).map (fun (l,r) => (f a::l,r))) =
      ([],f a::s.map f)::(((splits s).map (fun (l,r) => (a::l,r))).map (mapTwoIndices21 f))
    apply congrArg (List.cons ([],f a::s.map f))
    rw [ih,List.map_map,List.map_map]
    apply congrArg (fun h => (splits s).map h)
    funext p
    cases p
    rfl

private def rowsForSplit21 {A : Type} (p : List A × List A) : List (ThreePieces A) :=
  ((splits p.2).filter (fun z => !z.1.isEmpty)).map (fun (v,r) => (p.1,v,r))

private theorem mappedInner21 {A B : Type} (f : A → B) (L : List A) (s : List (List A × List A)) :
    (((s.map (mapTwoIndices21 f)).filter (fun z => !z.1.isEmpty)).map
      (fun (v,r) => (L.map f,v,r))) =
    (((s.filter (fun z => !z.1.isEmpty)).map (fun (v,r) => (L,v,r))).map (mapThreeIndices21 f)) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨v,r⟩ := p
    cases v with
    | nil => exact ih
    | cons a v => exact congrArg (List.cons (L.map f,(a::v).map f,r.map f)) ih

private theorem insertionOnMapped21 {A B : Type} (f : A → B) (w : List A) :
    insertionSites (w.map f) = (insertionSites w).map (mapThreeIndices21 f) := by
  have row (p : List A × List A) : rowsForSplit21 (mapTwoIndices21 f p) =
      (rowsForSplit21 p).map (mapThreeIndices21 f) := by
    obtain ⟨l,r⟩ := p
    change (((splits (r.map f)).filter (fun z => !z.1.isEmpty)).map
      (fun (v,s) => (l.map f,v,s))) = _
    rw [splitsOnMapped21]
    exact mappedInner21 f l (splits r)
  have all (ps : List (List A × List A)) :
      ((ps.map (mapTwoIndices21 f)).flatMap rowsForSplit21) =
        (ps.flatMap rowsForSplit21).map (mapThreeIndices21 f) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change rowsForSplit21 (mapTwoIndices21 f p) ++ ((ps.map (mapTwoIndices21 f)).flatMap rowsForSplit21) =
        (rowsForSplit21 p ++ ps.flatMap rowsForSplit21).map (mapThreeIndices21 f)
      rw [List.map_append,row,ih]
  change (splits (w.map f)).flatMap rowsForSplit21 = ((splits w).flatMap rowsForSplit21).map _
  rw [splitsOnMapped21]
  exact all _

theorem actual_dJ_read_on_original_site_lists21 {k A : Type} [Field k] (g : A → ℤ) (m : Ops k A)
    (w : List A) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    bareCobBlockDifferential21 M (w.map e) =
      ((insertionSites w).map (fun p => bareCobOneBlockLinear21 k
         (insertAt (susp J) M (p.1.map e,p.2.1.map e,p.2.2.map e)))).sum -
      ((splits w).map (fun p => bareCobSplit21 k (p.1.map e) (p.2.map e))).sum := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  change bareCobBlockDifferential21 M (w.map e) = _
  rw [bareCobBlockDifferential21,insertionBar_word,insertionOnMapped21,splitsOnMapped21,map_list_sum]
  simp only [List.map_map]
  rfl

#print axioms actual_dJ_read_on_original_site_lists21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

/-! ## Component 13: actualDScreens -/
/-! Suffix after actual_native_marked_{insertion,split}_cases21 and
actual_disjoint_whole_row_in_idealImage21 / actual_signed_marked_split_in_idealImage21.
This screens *actual original rows* in the fixed Hom quotient of the raw vector space. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actual_marked_quotient_insertion_screen21 (W : Objectwise H g u m) {i l j : O}
    (P Q : List A) (h : H.Path i l (P++u j::Q)) {L V R : List A} (site : (L,V,R)∈insertionSites (P++u j::Q)) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    let S := (unitSpan W i l).map (bareLinear k e i l)
    S.mkQ (bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e)))=0 ∨
      (∃ b, V=[u j,b] ∧ P=L ∧ Q=b::R) ∨ (∃ a, V=[a,u j] ∧ P=L++[a] ∧ Q=R) := by
  classical
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let S := (unitSpan W i l).map (bareLinear k e i l)
  let v := bareCobOneBlockLinear21 k (insertAt (susp J) M (L.map e,V.map e,R.map e))
  change S.mkQ v=0 ∨ _ ∨ _
  have out (h₀ : u j∈L ∨ u j∈R) : S.mkQ v=0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (actual_disjoint_whole_row_in_idealImage21 W h site h₀)
  rcases actual_native_marked_insertion_cases21 W P Q h site with
    ⟨t,hL,_⟩ | ⟨t,hR,_⟩ | zero | ⟨b,ht,hp,hq,_,_⟩ | ⟨b,ht,hp,hq,_,_⟩
  · exact Or.inl (out (Or.inl (by rw [hL]; simp)))
  · exact Or.inl (out (Or.inr (by rw [hR]; simp)))
  · left
    have ex := actual_insertAt_original_finite_row21 g m L V R
    change v = _ at ex
    have hz : v=0 := by simpa only [zero,Finsupp.support_zero,Finset.sum_empty] using ex
    rw [hz,map_zero]
  · exact Or.inr (Or.inl ⟨b,ht,hp,hq⟩)
  · exact Or.inr (Or.inr ⟨b,ht,hp,hq⟩)

theorem actual_marked_quotient_split_screen21 (W : Objectwise H g u m) {i l j : O}
    (P Q : List A) (h : H.Path i l (P++u j::Q)) {L R : List A} (site : (L,R)∈splits (P++u j::Q)) :
    let e := originalCOSDegreeLabel21 g
    let S := (unitSpan W i l).map (bareLinear k e i l)
    S.mkQ (bareCobSplit21 k (L.map e) (R.map e))=0 ∨
      (P=[] ∧ L=[u j] ∧ R=Q) ∨ (Q=[] ∧ R=[u j] ∧ L=P) := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let S := (unitSpan W i l).map (bareLinear k e i l)
  let t := bareCobSplit21 k (L.map e) (R.map e)
  change S.mkQ t=0 ∨ _ ∨ _
  have nilB : bareCobOneBlock21 k (J:=J) []=0 := by simp [bareCobOneBlock21]
  by_cases hl : L=[]
  · left
    change S.mkQ (bareCobSplit21 k (L.map e) (R.map e))=0
    rw [hl,List.map_nil,bareCobSplit21,nilB,zero_mul,smul_zero,map_zero]
  by_cases hr : R=[]
  · left
    change S.mkQ (bareCobSplit21 k (L.map e) (R.map e))=0
    rw [hr,List.map_nil,bareCobSplit21,nilB,mul_zero,smul_zero,map_zero]
  have vanish (K : (2≤L.length ∧ u j∈L) ∨ (2≤R.length ∧ u j∈R)) : S.mkQ t=0 := by
    have ht : -t∈S := actual_signed_marked_split_in_idealImage21 (k:=k) W h site hl hr K
    exact (Submodule.Quotient.mk_eq_zero S).mpr ((neg_neg t) ▸ (S.neg_mem ht))
  rcases actual_native_marked_split_cases21 (u j) P Q site with lm | rm | le | re
  · exact Or.inl (vanish (Or.inl lm))
  · exact Or.inl (vanish (Or.inr rm))
  · exact Or.inr (Or.inl le)
  · exact Or.inr (Or.inr re)

#print axioms actual_marked_quotient_insertion_screen21
#print axioms actual_marked_quotient_split_screen21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! The endpoint exceptions, in their prescribed original Hom submodule (not
just a relation in a putative globally unital algebra). -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem unitImageAt21 {J : ℤ → Type} (W : Objectwise H g u m) (e : A → Sigma J)
    {x i y : O} (P : Macro H x i) (T : Macro H i y) :
    bareRead k e P * bareCobOneBlock21 k [e (u i)] * bareRead k e T -
      bareRead k e P * bareRead k e T ∈ (unitSpan W x y).map (bareLinear k e x y) := by
  refine ⟨Finsupp.single (paste (paste P (eta W i)) T) 1 - Finsupp.single (paste P T) 1,
    Submodule.subset_span (Rel.unit (W:=W) i P T),?_⟩
  have hi : bareRead k e (eta W i) = bareCobOneBlock21 k [e (u i)] := mul_one _
  simp only [map_sub,bareLinear,Finsupp.linearCombination_single,one_smul,bareRead_paste,hi]

theorem actual_dJ_markedEndpoints_mem21 (W : Objectwise H g u m) {s i j t : O}
    (a : HomLabel H i j) (ps : {w : List A // H.Path s i w}) (rs : {w : List A // H.Path j t w})
    {p₁ q₁ p₂ q₂ : O} (X₁ : Macro H p₁ i) (Y₁ : Macro H t q₁)
    (X₂ : Macro H p₂ s) (Y₂ : Macro H j q₂) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let P := ps.val.map e
    let R := rs.val.map e
    let x := e a.val
    let zi := e (u i)
    let zj := e (u j)
    (bareRead k e X₁ * (bareCobOneBlockLinear21 k (insertAt (susp J) M ([],[zi,x],R)) -
       bareCobSplit21 k [zi] (x::R)) * bareRead k e Y₁ ∈
         (unitSpan W p₁ q₁).map (bareLinear k e p₁ q₁)) ∧
    (bareRead k e X₂ * (bareCobOneBlockLinear21 k (insertAt (susp J) M (P,[x,zj],[])) -
       bareCobSplit21 k (P++[x]) [zj]) * bareRead k e Y₂ ∈
         (unitSpan W p₂ q₂).map (bareLinear k e p₂ q₂)) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let P := ps.val.map e
  let R := rs.val.map e
  let x := e a.val
  let zi := e (u i)
  let zj := e (u j)
  let B := bareCobOneBlock21 k (J:=J)
  let tL := bareCobOneBlockLinear21 k (insertAt (susp J) M ([],[zi,x],R)) -
    bareCobSplit21 k [zi] (x::R)
  let tR := bareCobOneBlockLinear21 k (insertAt (susp J) M (P,[x,zj],[])) -
    bareCobSplit21 k (P++[x]) [zj]
  let c := koszulSign k (degree (susp J) (P++[x]))
  obtain ⟨left,right⟩ := originalCOS_markedEndpointSites21 W a ps rs
  change tL = B [zi]*B (x::R)-B (x::R) at left
  change tR = c • (B (P++[x])-B (P++[x])*B [zj]) at right
  change (bareRead k e X₁ * tL * bareRead k e Y₁ ∈ _) ∧
    (bareRead k e X₂ * tR * bareRead k e Y₂ ∈ _)
  constructor
  · let N := block (a.val::rs.val) (.cons a.property.1 a.property.2 rs.property) (by simp)
    have rn : bareRead k e N = B (x::R) := mul_one _
    have good := unitImageAt21 (k:=k) W e X₁ (paste N Y₁)
    rw [bareRead_paste,rn] at good
    rw [left]
    simpa only [mul_sub,sub_mul,mul_assoc] using good
  · have hp : H.Path s j (ps.val++[a.val]) :=
      path_join ps.property (.cons a.property.1 a.property.2 (.nil j))
    let N := block (ps.val++[a.val]) hp (by simp)
    have rn : bareRead k e N = B (P++[x]) := by
      change B ((ps.val++[a.val]).map e) * 1 = B (P++[x])
      simp only [mul_one,List.map_append]
      rfl
    have good := unitImageAt21 (k:=k) W e (paste X₂ N) Y₂
    rw [bareRead_paste,rn] at good
    have negGood := ((unitSpan W p₂ q₂).map (bareLinear k e p₂ q₂)).neg_mem good
    rw [neg_sub] at negGood
    have scaled := ((unitSpan W p₂ q₂).map (bareLinear k e p₂ q₂)).smul_mem c negGood
    rw [right,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
    simpa only [mul_assoc] using scaled

#print axioms actual_dJ_markedEndpoints_mem21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 14: dWholeLeft -/
/-! Suffix after the two marked-quotient screens and endpoint membership; also
needs actual_dJ_read_on_original_site_lists21. This is the entire original
differential at *every length* starting with a marked vertex, not only its
exceptional two surviving summands. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift

theorem sumZeroAt21 {C G : Type} [AddCommMonoid G] (z : List C) (f : C → G)
    (h : ∀ a ∈ z, f a=0) : (z.map f).sum=0 := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change f a+(z.map f).sum=0
    rw [h a (by simp),ih (fun c hc => h c (List.mem_cons_of_mem _ hc)),add_zero]

theorem sumAtUnique21 {C G : Type} [AddCommMonoid G] (z : List C) (f : C → G) (b : C)
    (nd : z.Nodup) (hit : b∈z) (off : ∀ a∈z, a≠b → f a=0) : (z.map f).sum=f b := by
  classical
  induction z with
  | nil => simp at hit
  | cons a z ih =>
    obtain ⟨notin,nz⟩ := List.nodup_cons.mp nd
    by_cases h : a=b
    · subst a
      have zeros : (z.map f).sum=0 := sumZeroAt21 z f (fun c hc =>
        off c (List.mem_cons_of_mem _ hc) (by intro hh; exact notin (hh ▸ hc)))
      change f b+(z.map f).sum=f b
      rw [zeros,add_zero]
    · have hz := (List.mem_cons.mp hit).resolve_left (Ne.symm h)
      change f a+(z.map f).sum=f b
      rw [off a (by simp) h,zero_add]
      exact ih nz hz (fun c hc hcb => off c (List.mem_cons_of_mem _ hc) hcb)

theorem sumSitesInActualQuot21 {k A O : Type} [Field k] {H : Incidence A O}
    {g : A → ℤ} {u : O → A} {m : Ops k A} (W : Objectwise H g u m) (i l : O) (w : List A) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let S := (unitSpan W i l).map (bareLinear k e i l)
    S.mkQ (bareCobBlockDifferential21 M (w.map e)) =
      ((insertionSites w).map (fun p => S.mkQ (bareCobOneBlockLinear21 k
         (insertAt (susp J) M (p.1.map e,p.2.1.map e,p.2.2.map e))))).sum -
      ((splits w).map (fun p => S.mkQ (bareCobSplit21 k (p.1.map e) (p.2.map e)))).sum := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let S := (unitSpan W i l).map (bareLinear k e i l)
  have h := congrArg S.mkQ (actual_dJ_read_on_original_site_lists21 g m w)
  simpa only [map_sub,map_list_sum,List.map_map,Function.comp_def] using h

theorem actual_dJ_whole_left_marked_block21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A} (W : Objectwise H g u m)
    {i j t : O} (a : HomLabel H i j) (rs : {w : List A // H.Path j t w}) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareCobOneBlock21 k ((u i::a.val::rs.val).map e)) ∈
      (unitSpan W i t).map (bareLinear k e i t) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let S := (unitSpan W i t).map (bareLinear k e i t)
  let w := u i::a.val::rs.val
  let i₀ : ThreePieces A := ([],[u i,a.val],rs.val)
  let s₀ : List A × List A := ([u i],a.val::rs.val)
  let I (p : ThreePieces A) := S.mkQ (bareCobOneBlockLinear21 k
    (insertAt (susp J) M (p.1.map e,p.2.1.map e,p.2.2.map e)))
  let G (p : List A × List A) := S.mkQ (bareCobSplit21 k (p.1.map e) (p.2.map e))
  have path : H.Path i t w := .cons (W.unit_src i) (W.unit_tgt i) (.cons a.property.1 a.property.2 rs.property)
  have imem : i₀ ∈ insertionSites w := mem_insertionSites.mpr ⟨rfl,by simp⟩
  have smem : s₀ ∈ splits w := mem_splits.mpr rfl
  have io (p : ThreePieces A) (hp : p ∈ insertionSites w) (ne : p≠i₀) : I p=0 := by
    obtain ⟨L,V,R⟩ := p
    have screen := actual_marked_quotient_insertion_screen21 W [] (a.val::rs.val) path hp
    change I (L,V,R)=0 ∨ _ ∨ _ at screen
    rcases screen with hz | ⟨b,hv,hp',hq⟩ | ⟨b,_,hp',_⟩
    · exact hz
    · obtain ⟨ha,hr⟩ := List.cons.inj hq
      exact (ne (Prod.ext hp'.symm (Prod.ext (hv.trans (congrArg (fun z => [u i,z]) ha.symm)) hr.symm))).elim
    · have nl : L++[b] ≠ [] := by simp
      exact (nl hp'.symm).elim
  have so (p : List A × List A) (hp : p∈splits w) (ne : p≠s₀) : G p=0 := by
    obtain ⟨L,R⟩ := p
    have screen := actual_marked_quotient_split_screen21 W [] (a.val::rs.val) path hp
    change G (L,R)=0 ∨ _ ∨ _ at screen
    rcases screen with hz | ⟨_,hl,hr⟩ | ⟨false',_,_⟩
    · exact hz
    · exact (ne (Prod.ext hl hr)).elim
    · cases false'
  have hi := sumAtUnique21 _ I i₀ (insertionSites_nodup w) imem io
  have hs := sumAtUnique21 _ G s₀ (splits_nodup w) smem so
  have endpoint := (actual_dJ_markedEndpoints_mem21 W a ⟨[],.nil i⟩ rs
    (empty H i) (empty H t) (empty H i) (empty H j)).1
  let bI := bareCobOneBlockLinear21 k (insertAt (susp J) M ([],[e (u i),e a.val],rs.val.map e))
  let bS := bareCobSplit21 k [e (u i)] (e a.val::rs.val.map e)
  change (1 : RawBlockAlgebra21 k J)*(bI-bS)*1 ∈ S at endpoint
  rw [one_mul,mul_one] at endpoint
  have cancel : I i₀-G s₀=0 := by
    change S.mkQ bI-S.mkQ bS=0
    rw [←map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr endpoint
  have whole := sumSitesInActualQuot21 W i t w
  change S.mkQ (bareCobBlockDifferential21 M (w.map e)) =
    ((insertionSites w).map I).sum-((splits w).map G).sum at whole
  have nm : w.map e≠[] := by simp [w]
  have rep : bareCobOneBlock21 k (w.map e)=bareBlock21 k ⟨w.map e,nm⟩ := by
    simp [bareCobOneBlock21,nm]
  change rawCobDifferential21 M (bareCobOneBlock21 k (w.map e)) ∈ S
  rw [rep,rawCobDifferential_block21]
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact whole.trans ((congrArg₂ (·-·) hi hs).trans cancel)

#print axioms actual_dJ_whole_left_marked_block21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

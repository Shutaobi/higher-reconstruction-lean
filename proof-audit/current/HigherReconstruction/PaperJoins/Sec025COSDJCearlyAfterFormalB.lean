import HigherReconstruction.PaperJoins.Sec025COSDJWholeLeftMarkedBlock

/-! ## Component 15: anyInterior21 -/
/-! Two adjacent actual sites at the selected vertex of an *arbitrary*
composable word. Only the two local W rows are used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

theorem originalCOS_colored_interior_cancels21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {i j l s t : O} (a : HomLabel H i j) (b : HomLabel H j l)
    (ps : {w : List A // H.Path s i w}) (rs : {w : List A // H.Path l t w}) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let L := ps.val.map e
    let R := rs.val.map e
    let x := e a.val
    let z := e (u j)
    let y := e b.val
    insertAt (susp J) M (L,[x,z],y::R)+insertAt (susp J) M (L++[x],[z,y],R)=0 := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let L := ps.val.map e
  let R := rs.val.map e
  let x := e a.val
  let z := e (u j)
  let y := e b.val
  have gx : susp J x = g a.val := by change g a.val+1-1=g a.val; omega
  have hr : M [x,z] = Finsupp.single x (koszulSign k (susp J x)) := by
    rw [gx]
    change Finsupp.mapDomain e (m [a.val,u j]) = _
    have h := W.runit a.val
    rw [a.property.2] at h
    rw [h,Finsupp.mapDomain_single]
  have hl : M [z,y] = Finsupp.single y (-1:k) := by
    change Finsupp.mapDomain e (m [u j,b.val]) = _
    have h := W.lunit b.val
    rw [b.property.1] at h
    rw [h,Finsupp.mapDomain_single]
  have hw : ((L++[x])++[y])++R = (L++[x])++(y::R) := List.append_assoc (L++[x]) [y] R
  have hx : degree (susp J) [x] = susp J x := by simp [degree]
  have hd : degree (susp J) (L++[x]) = degree (susp J) L+susp J x :=
    (degree_append (susp J) L [x]).trans (congrArg (degree (susp J) L + ·) hx)
  change insertAt (susp J) M (L,[x,z],y::R)+insertAt (susp J) M (L++[x],[z,y],R)=0
  rw [cosInsertAt_single_coefficient21 M L [x,z] (y::R) x _ hr,
    cosInsertAt_single_coefficient21 M (L++[x]) [z,y] R y (-1) hl,
    hw,hd,koszulSign_add,mul_neg_one,neg_smul,add_neg_cancel]

#print axioms originalCOS_colored_interior_cancels21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

/-! ## Component 16: dWholeRI -/
/-! Suffix after the all-left marked block proof and the actual same-color
all-prefix interior cancellation. Now right endpoint + interior, with both
true original lists and two distinct source positions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem snocUnique21 {C : Type} {p q : List C} {a b : C} (h : p++[a]=q++[b]) :
    p=q ∧ a=b := by
  have rev : a::p.reverse=b::q.reverse := by simpa using congrArg List.reverse h
  obtain ⟨ab,pq⟩ := List.cons.inj rev
  exact ⟨by simpa using congrArg List.reverse pq,ab⟩

private theorem splitAcc21 {C G : Type} [AddCommMonoid G] (L : List C) (f a b : C → G)
    (h : ∀ z∈L, f z=a z+b z) : (L.map f).sum=(L.map a).sum+(L.map b).sum := by
  induction L with
  | nil => exact (add_zero 0).symm
  | cons x L ih =>
    change f x+(L.map f).sum=(a x+(L.map a).sum)+(b x+(L.map b).sum)
    rw [h x (by simp),ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact add_add_add_comm _ _ _ _

private theorem sumAtTwo21 {C G : Type} [AddCommMonoid G] (L : List C) (f : C → G) (x y : C)
    (nd : L.Nodup) (hx : x∈L) (hy : y∈L) (ne : x≠y)
    (apart : ∀ z∈L, z≠x → z≠y → f z=0) : (L.map f).sum=f x+f y := by
  classical
  let a (w : C) := if w=x then f x else 0
  let b (w : C) := if w=y then f y else 0
  have eq (w : C) (hw : w∈L) : f w=a w+b w := by
    by_cases h : w=x
    · subst w
      simp [a,b,ne]
    by_cases v : w=y
    · subst w
      simp [a,b,h]
    rw [apart w hw h v]
    simp [a,b,h,v]
  have sx := sumAtUnique21 L a x nd hx (fun z _ h => by simp [a,h])
  have sy := sumAtUnique21 L b y nd hy (fun z _ h => by simp [b,h])
  have both := (splitAcc21 L f a b eq).trans (congrArg₂ (·+·) sx sy)
  simpa [a,b] using both

theorem actual_dJ_whole_right_marked_block21 (W : Objectwise H g u m) {s i j : O}
    (a : HomLabel H i j) (ps : {w : List A // H.Path s i w}) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareCobOneBlock21 k (((ps.val++[a.val])++[u j]).map e)) ∈
      (unitSpan W s j).map (bareLinear k e s j) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let S := (unitSpan W s j).map (bareLinear k e s j)
  let p := ps.val++[a.val]
  let w := p++[u j]
  let i₀ : ThreePieces A := (ps.val,[a.val,u j],[])
  let s₀ : List A × List A := (p,[u j])
  let F (z : ThreePieces A) := S.mkQ (bareCobOneBlockLinear21 k
    (insertAt (susp J) M (z.1.map e,z.2.1.map e,z.2.2.map e)))
  let G (z : List A × List A) := S.mkQ (bareCobSplit21 k (z.1.map e) (z.2.map e))
  have path : H.Path s j w := path_join (path_join ps.property (.cons a.property.1 a.property.2 (.nil j)))
    (.cons (W.unit_src j) (W.unit_tgt j) (.nil j))
  have hi : i₀∈insertionSites w := by
    apply mem_insertionSites.mpr
    refine ⟨?_,by simp⟩
    simp [w,p,List.append_assoc]
  have hs : s₀∈splits w := mem_splits.mpr rfl
  have io (z : ThreePieces A) (hz : z∈insertionSites w) (ne : z≠i₀) : F z=0 := by
    obtain ⟨L,V,R⟩ := z
    have how := actual_marked_quotient_insertion_screen21 W p [] path hz
    change F (L,V,R)=0 ∨ _ ∨ _ at how
    rcases how with q0 | ⟨b,_,_,hq⟩ | ⟨b,hv,hp,hq⟩
    · exact q0
    · cases hq
    · have h : ps.val=L ∧ a.val=b := snocUnique21 hp
      exact (ne (Prod.ext h.1.symm (Prod.ext (hv.trans (congrArg (fun z => [z,u j]) h.2.symm)) hq.symm))).elim
  have so (z : List A × List A) (hz : z∈splits w) (ne : z≠s₀) : G z=0 := by
    obtain ⟨L,R⟩ := z
    have how := actual_marked_quotient_split_screen21 W p [] path hz
    change G (L,R)=0 ∨ _ ∨ _ at how
    rcases how with q0 | ⟨hp,_,_⟩ | ⟨_,hr,hl⟩
    · exact q0
    · have hv : p≠[] := by simp [p]
      exact (hv hp).elim
    · exact (ne (Prod.ext hl hr)).elim
  have cI := sumAtUnique21 _ F i₀ (insertionSites_nodup w) hi io
  have cS := sumAtUnique21 _ G s₀ (splits_nodup w) hs so
  have endp := (actual_dJ_markedEndpoints_mem21 W a ps ⟨[],.nil j⟩
    (empty H i) (empty H j) (empty H s) (empty H j)).2
  let bi := bareCobOneBlockLinear21 k
    (insertAt (susp J) M (ps.val.map e,[e a.val,e (u j)],[]))
  let bs := bareCobSplit21 k (ps.val.map e++[e a.val]) [e (u j)]
  change (1 : RawBlockAlgebra21 k J)*(bi-bs)*1∈S at endp
  rw [one_mul,mul_one] at endp
  have fs : G s₀=S.mkQ bs := by
    change S.mkQ (bareCobSplit21 k ((ps.val++[a.val]).map e) [e (u j)])=_
    rw [List.map_append]
    rfl
  have cancel : F i₀-G s₀=0 := by
    rw [fs]
    change S.mkQ bi-S.mkQ bs=0
    rw [←map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr endp
  have whole := sumSitesInActualQuot21 W s j w
  change S.mkQ (bareCobBlockDifferential21 M (w.map e))=
    ((insertionSites w).map F).sum-((splits w).map G).sum at whole
  have nm : w.map e≠[] := by simp [w,p]
  have rep : bareCobOneBlock21 k (w.map e)=bareBlock21 k ⟨w.map e,nm⟩ := by simp [bareCobOneBlock21,nm]
  change rawCobDifferential21 M (bareCobOneBlock21 k (w.map e))∈S
  rw [rep,rawCobDifferential_block21]
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact whole.trans ((congrArg₂ (·-·) cI cS).trans cancel)

theorem actual_dJ_whole_interior_marked_block21 (W : Objectwise H g u m) {s i j l t : O}
    (a : HomLabel H i j) (b : HomLabel H j l)
    (ps : {w : List A // H.Path s i w}) (rs : {w : List A // H.Path l t w}) :
    let J := fun n : ℤ => {v : A // g v=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareCobOneBlock21 k (((ps.val++[a.val])++u j::b.val::rs.val).map e)) ∈
      (unitSpan W s t).map (bareLinear k e s t) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let S := (unitSpan W s t).map (bareLinear k e s t)
  let p := ps.val++[a.val]
  let q := b.val::rs.val
  let w := p++u j::q
  let l₀ : ThreePieces A := (ps.val,[a.val,u j],q)
  let r₀ : ThreePieces A := (p,[u j,b.val],rs.val)
  let F (z : ThreePieces A) := S.mkQ (bareCobOneBlockLinear21 k
    (insertAt (susp J) M (z.1.map e,z.2.1.map e,z.2.2.map e)))
  let G (z : List A × List A) := S.mkQ (bareCobSplit21 k (z.1.map e) (z.2.map e))
  have path : H.Path s t w := path_join (path_join ps.property (.cons a.property.1 a.property.2 (.nil j)))
    (.cons (W.unit_src j) (W.unit_tgt j) (.cons b.property.1 b.property.2 rs.property))
  have lm : l₀∈insertionSites w := by
    apply mem_insertionSites.mpr
    refine ⟨?_,by simp⟩
    simp [w,p,q,List.append_assoc]
  have rm : r₀∈insertionSites w := by
    apply mem_insertionSites.mpr
    refine ⟨?_,by simp⟩
    simp [w,p,q,List.append_assoc]
  have diff : l₀≠r₀ := by
    intro h
    have h' := congrArg (fun z : ThreePieces A => z.1.length) h
    change ps.val.length=(ps.val++[a.val]).length at h'
    simp at h'
  have io (z : ThreePieces A) (hz : z∈insertionSites w) (nl : z≠l₀) (nr : z≠r₀) : F z=0 := by
    obtain ⟨L,V,R⟩ := z
    have how := actual_marked_quotient_insertion_screen21 W p q path hz
    change F (L,V,R)=0 ∨ _ ∨ _ at how
    rcases how with q0 | ⟨b',hv,hp,hq⟩ | ⟨a',hv,hp,hq⟩
    · exact q0
    · have h : b.val=b' ∧ rs.val=R := List.cons.inj hq
      exact (nr (Prod.ext hp.symm (Prod.ext (hv.trans (congrArg (fun z => [u j,z]) h.1.symm)) h.2.symm))).elim
    · have h : ps.val=L ∧ a.val=a' := snocUnique21 hp
      exact (nl (Prod.ext h.1.symm (Prod.ext (hv.trans (congrArg (fun z => [z,u j]) h.2.symm)) hq.symm))).elim
  have so (z : List A × List A) (hz : z∈splits w) : G z=0 := by
    obtain ⟨L,R⟩ := z
    have how := actual_marked_quotient_split_screen21 W p q path hz
    change G (L,R)=0 ∨ _ ∨ _ at how
    rcases how with q0 | ⟨hp,_,_⟩ | ⟨hq,_,_⟩
    · exact q0
    · have pn : p≠[] := by simp [p]
      exact (pn hp).elim
    · have qn : q ≠ [] := List.cons_ne_nil _ _
      exact (qn hq).elim
  have cI := sumAtTwo21 _ F l₀ r₀ (insertionSites_nodup w) lm rm diff io
  have cS := sumZeroAt21 _ G so
  have native := originalCOS_colored_interior_cancels21 W a b ps rs
  let P₀ := ps.val.map e
  let R₀ := rs.val.map e
  let x := e a.val
  let y := e b.val
  let z := e (u j)
  let QL := S.mkQ.comp (bareCobOneBlockLinear21 k (J:=J))
  have native' := congrArg QL native
  have cancel : F l₀+F r₀=0 := by
    change QL (insertAt (susp J) M (P₀,[x,z],y::R₀)) +
      QL (insertAt (susp J) M ((ps.val++[a.val]).map e,[z,y],R₀)) = 0
    rw [List.map_append]
    simpa only [map_add,map_zero] using native'
  have whole := sumSitesInActualQuot21 W s t w
  change S.mkQ (bareCobBlockDifferential21 M (w.map e))=
    ((insertionSites w).map F).sum-((splits w).map G).sum at whole
  rw [cI,cS,sub_zero,cancel] at whole
  have nm : w.map e≠[] := by simp [w,p,q]
  have rep : bareCobOneBlock21 k (w.map e)=bareBlock21 k ⟨w.map e,nm⟩ := by simp [bareCobOneBlock21,nm]
  change rawCobDifferential21 M (bareCobOneBlock21 k (w.map e))∈S
  rw [rep,rawCobDifferential_block21]
  exact (Submodule.Quotient.mk_eq_zero S).mp whole

#print axioms actual_dJ_whole_right_marked_block21
#print axioms actual_dJ_whole_interior_marked_block21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 17: allMarkedBlocks -/
/-! Suffix after the three actual whole-block differential laws. Extract a
single marked occurrence from an arbitrary genuine original path. It may
have other marks, with identical or different values; they are never summed
as independent proofs of the same generator differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem occurrenceForm21 {C : Type} (a : C) (w : List C) (h : a∈w) :
    ∃ P Q, w=P++a::Q := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rcases List.mem_cons.mp h with eq | hit
    · exact ⟨[],w,congrArg (fun b => b::w) eq.symm⟩
    · obtain ⟨P,Q,hq⟩ := ih hit
      exact ⟨b::P,Q,congrArg (List.cons b) hq⟩

private theorem lastForm21 {C : Type} (P : List C) : P=[] ∨ ∃ L a, P=L++[a] := by
  induction P with
  | nil => exact Or.inl rfl
  | cons a P ih =>
    rcases ih with rfl | ⟨L,b,eq⟩
    · exact Or.inr ⟨[],a,rfl⟩
    · exact Or.inr ⟨a::L,b,congrArg (List.cons a) eq⟩

private theorem emptyPathVertex21 {x y : O} (h : H.Path x y []) : x=y := by cases h; rfl

theorem actual_dJ_all_marked_blocks21 (W : Objectwise H g u m) {i l j : O} {w : List A}
    (hw : H.Path i l w) (big : 2≤w.length) (hit : u j∈w) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareCobOneBlock21 k (w.map e)) ∈
      (unitSpan W i l).map (bareLinear k e i l) := by
  obtain ⟨P,Q,rfl⟩ := occurrenceForm21 (u j) w hit
  rcases lastForm21 P with rfl | ⟨L,a,rfl⟩
  · cases Q with
    | nil => simp at big
    | cons b R =>
      change H.Path i l (u j::b::R) at hw
      cases hw with
      | cons hi hj h' =>
        cases h' with
        | cons hb ht rest =>
          have eq : i=j := hi.symm.trans (W.unit_src j)
          rw [eq]
          have hsrc : H.source b=j := hb.trans (hj.symm.trans (W.unit_tgt j))
          exact actual_dJ_whole_left_marked_block21 W
            (⟨b,hsrc,ht⟩ : HomLabel H j _) ⟨R,rest⟩
  · have re : H.Path i l (L++a::u j::Q) := by
      simpa only [List.append_assoc] using hw
    obtain ⟨s,pre,mid⟩ := cut re
    cases Q with
    | nil =>
      cases mid with
      | cons ha hmid rest =>
        cases rest with
        | cons hζ hτ tail =>
          have hdest : H.target a=j := hmid.trans (hζ.symm.trans (W.unit_src j))
          have eq : l=j := (emptyPathVertex21 tail).symm.trans (hτ.symm.trans (W.unit_tgt j))
          subst l
          exact actual_dJ_whole_right_marked_block21 W (⟨a,ha,hdest⟩ : HomLabel H s j) ⟨L,pre⟩
    | cons b R =>
      cases mid with
      | cons ha hmid rest =>
        cases rest with
        | cons hζ hτ tail =>
          cases tail with
          | cons hb ht after =>
            have hdest : H.target a=j := hmid.trans (hζ.symm.trans (W.unit_src j))
            have hsrc : H.source b=j := hb.trans (hτ.symm.trans (W.unit_tgt j))
            exact actual_dJ_whole_interior_marked_block21 W
              (⟨a,ha,hdest⟩ : HomLabel H s j) (⟨b,hsrc,ht⟩ : HomLabel H j _) ⟨L,pre⟩ ⟨R,after⟩

#print axioms actual_dJ_all_marked_blocks21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! ## Component 18: typedContextIdeal -/
/-! Composition with genuine original paths preserves the *colored*
relation span. Both basic relation constructors are processed, not
postulated. The raw corollary is only at the indicated endpoints. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem p_assoc21 {i j s t : O} (X : Macro H i j) (Y : Macro H j s) (Z : Macro H s t) :
    paste (paste X Y) Z = paste X (paste Y Z) := Subtype.ext (List.append_assoc X.val Y.val Z.val)

theorem actual_context_preserves_span21 (W : Objectwise H g u m) {i j s t : O}
    (P : Macro H i j) (T : Macro H s t) (v : Macro H j s →₀ k) (hv : v ∈ unitSpan W j s) :
    (Finsupp.lmapDomain k k (fun X : Macro H j s => paste (paste P X) T)) v ∈ unitSpan W i t := by
  let f := Finsupp.lmapDomain k k (fun X : Macro H j s => paste (paste P X) T)
  have sub : unitSpan W j s ≤ (unitSpan W i t).comap f := by
    apply Submodule.span_le.mpr
    intro z hz
    change Rel W j s z at hz
    change f z ∈ unitSpan W i t
    cases hz with
    | unit a L R =>
      have h : Finsupp.single (paste (paste (paste P L) (eta W a)) (paste R T)) (1:k) -
          Finsupp.single (paste (paste P L) (paste R T)) 1 ∈ unitSpan W i t :=
        Submodule.subset_span (Rel.unit (W:=W) a (paste P L) (paste R T))
      rw [map_sub]
      simpa only [f,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,p_assoc21] using h
    | marked a b L R w hp ne long j hit =>
      have h : Finsupp.single (paste (paste (paste P L) (block w hp ne)) (paste R T)) (1:k) ∈ unitSpan W i t :=
        Submodule.subset_span (Rel.marked (W:=W) a b (paste P L) (paste R T) w hp ne long j hit)
      simpa only [f,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,p_assoc21] using h
  exact sub hv

private theorem contextRead21 {J : ℤ → Type} (e : A → Sigma J) {i j s t : O}
    (P : Macro H i j) (T : Macro H s t) (v : Macro H j s →₀ k) :
    bareLinear k e i t ((Finsupp.lmapDomain k k (fun X : Macro H j s => paste (paste P X) T)) v) =
      bareRead k e P * bareLinear k e j s v * bareRead k e T := by
  have atom {a b : O} (X : Macro H a b) (c : k) : bareLinear k e a b (Finsupp.single X c) = c • bareRead k e X :=
    Finsupp.linearCombination_single (v:=fun z : Macro H a b => bareRead k e z) k c X
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero,mul_zero,zero_mul]
  | add f h hf hh => simp only [map_add,mul_add,add_mul,hf,hh]
  | single X c =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,atom,atom,bareRead_paste,bareRead_paste,
      mul_smul_comm,smul_mul_assoc]

theorem actual_raw_context_preserves_span21 (W : Objectwise H g u m) {J : ℤ → Type}
    (e : A → Sigma J) {i j s t : O} (P : Macro H i j) (T : Macro H s t) {z : RawBlockAlgebra21 k J}
    (hz : z ∈ (unitSpan W j s).map (bareLinear k e j s)) :
    bareRead k e P * z * bareRead k e T ∈ (unitSpan W i t).map (bareLinear k e i t) := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨_,actual_context_preserves_span21 W P T v hv,contextRead21 e P T v⟩

#print axioms actual_context_preserves_span21
#print axioms actual_raw_context_preserves_span21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

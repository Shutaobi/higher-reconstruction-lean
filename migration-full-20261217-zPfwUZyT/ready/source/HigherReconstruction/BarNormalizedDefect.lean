import HigherReconstruction.BarBianchi

/-!
# Strict-unit normalization of the actual bar defect

Tag a *particular* occurrence of the unit before expanding the finite
cuts and insertions. A repeated unit elsewhere does not duplicate an
endpoint term. The tagged occurrence is then erased in the actual
Taylor evaluation.
-/

namespace HigherReconstruction.BarNormalizedDefect

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarBianchi
  HigherReconstruction.BarMarked

variable {k A B : Type*} [Field k]

/-- The precise suspended conventions for a minimal strictly unital
bar operation. These are the input conditions of the original
proposition, not a condition on the *defect*. -/
structure UnitOps (g : A → ℤ) (u : A) (m : List A → Letters k A) : Prop where
  degree_unit : g u = -1
  unary_zero : ∀ a, m [a] = 0
  unit_left : ∀ a, m [u,a] = - Finsupp.single a 1
  unit_right : ∀ a, m [a,u] = koszulSign k (g a) • Finsupp.single a 1
  higher_zero : ∀ w, u ∈ w → 3 ≤ w.length → m w = 0

private def erase (u : A) (w : List (Option A)) : List A :=
  w.map fun a => a.getD u

private def tagged (L R : List A) : List (Option A) :=
  L.map some ++ none :: R.map some

@[simp] private theorem erase_nil (u : A) : erase u [] = [] := rfl
@[simp] private theorem erase_cons (u : A) (a : Option A) (w : List (Option A)) :
    erase u (a::w) = a.getD u :: erase u w := rfl
@[simp] private theorem erase_append (u : A) (l r : List (Option A)) :
    erase u (l++r) = erase u l ++ erase u r := List.map_append ..
@[simp] private theorem erase_some (u : A) (L : List A) : erase u (L.map some) = L := by
  induction L with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons,erase_cons] using congrArg (List.cons a) ih
@[simp] private theorem erase_tagged (u : A) (L R : List A) :
    erase u (tagged L R) = L ++ u :: R := by simp [tagged]
@[simp] private theorem erase_length (u : A) (w : List (Option A)) :
    (erase u w).length = w.length := List.length_map ..
private theorem hit_erase (u : A) {w : List (Option A)} (h : none ∈ w) : u ∈ erase u w :=
  List.mem_map.mpr ⟨none,h,rfl⟩

private theorem count_none (w : List (Option A)) :
    0 < w.countP Option.isNone ↔ none ∈ w := by
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    cases x with
    | none => exact hx
    | some a => simp at h
  · intro hx
    exact ⟨none,hx,rfl⟩

@[simp] private theorem count_some (w : List A) :
    (w.map some).countP Option.isNone = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

@[simp] private theorem count_tagged (L R : List A) :
    (tagged L R).countP Option.isNone = 1 := by
  simp only [tagged,List.countP_append,count_some,List.countP_cons]
  rfl

private theorem tag_hit (L R : List A) : none ∈ tagged L R := by simp [tagged]

/-- Comparing two prefixes ending at the same unique tagged null
does not depend on any decidable equality for the letters. -/
private theorem unique_tag {l r x y : List (Option A)} (hl : none ∉ l) (hx : none ∉ x)
    (e : l ++ none :: r = x ++ none :: y) : l = x ∧ r = y := by
  induction l generalizing x with
  | nil =>
    cases x with
    | nil => simpa using e
    | cons a x =>
      have q : none = a := by simpa using (List.cons.inj e).1
      exact (hx (by simp [← q])).elim
  | cons a l ih =>
    cases x with
    | nil =>
      have q : a = none := by simpa using (List.cons.inj e).1
      exact (hl (by simp [q])).elim
    | cons b x =>
      have ee : a = b ∧ l ++ none :: r = x ++ none :: y := by simpa using e
      have hh := ih (fun h => hl (List.mem_cons_of_mem _ h))
        (fun h => hx (List.mem_cons_of_mem _ h)) ee.2
      simp [ee.1,hh]

private theorem split_tag {L R : List A} {l r : List (Option A)}
    (e : l ++ none :: r = tagged L R) : l = L.map some ∧ r = R.map some := by
  have cut : l.countP Option.isNone + (r.countP Option.isNone + 1) = 1 := by
    simpa only [List.countP_append,List.countP_cons,count_tagged] using congrArg (List.countP Option.isNone) e
  have absent : none ∉ l := fun h => by have h₁ := count_none l |>.mpr h; omega
  exact unique_tag absent (by simp) e

private theorem no_double_tag {L R : List A} {l r : List (Option A)}
    (e : l ++ none :: none :: r = tagged L R) : False := by
  have cut : l.countP Option.isNone + (r.countP Option.isNone + 1 + 1) = 1 := by
    simpa only [List.countP_append,List.countP_cons,count_tagged] using congrArg (List.countP Option.isNone) e
  omega

private def mapSite (f : A → B) (p : ThreePieces A) : ThreePieces B :=
  (p.1.map f,p.2.1.map f,p.2.2.map f)

private theorem splits_map (f : A → B) (w : List A) :
    splits (w.map f) = (splits w).map (fun p => (p.1.map f,p.2.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,splits,ih,List.map_map]
    rfl

private theorem sites_map (f : A → B) (w : List A) :
    insertionSites (w.map f) = (insertionSites w).map (mapSite f) := by
  unfold insertionSites
  rw [splits_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro ⟨l,r⟩ _
  simp only [splits_map,List.filter_map,List.map_map,mapSite,Function.comp_def,List.isEmpty_map]

private theorem cuts_map (f : A → B) (w : List A) :
    cuts (w.map f) = (cuts w).map (List.map (List.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,cuts_cons,ih,cuts_cons,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    cases p <;> rfl

private theorem sum_split {I M : Type*} [AddCommMonoid M] (l : List I) (f g : I → M) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := List.sum_map_add

private theorem unique_sum {I M : Type*} [DecidableEq I] [AddCommMonoid M]
    (l : List I) (nodup : l.Nodup) (i : I) (z : M) :
    (l.map (fun j => if j = i then z else 0)).sum = if i ∈ l then z else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nodup
    by_cases ha : a = i
    · subst a
      simp [ne,ih nd]
    · simp [ha,Ne.symm ha,ih nd]

private theorem kills_degenerate (f : List A → Letters k B) (u : A)
    (norm : Normalized u f) {x : Words k A} (hx : x ∈ Degenerate k u) : taylor f x = 0 := by
  apply linear_kill _ (P := fun w => u ∈ w ∧ 2 ≤ w.length) _ hx
  intro w h
  rw [taylor_word]
  cases w with
  | nil => rfl
  | cons a w => exact norm _ h.1 h.2

private theorem source_piece_non_crossing (f : List A → Letters k B) (g : A → ℤ)
    (m : List A → Letters k A) (u : A) (norm : Normalized u f)
    (l U r : List A) (kept : u ∈ l ∨ u ∈ r) :
    taylor f (insertAt g m (l,U,r)) = 0 := by
  unfold insertAt
  simp only [map_smul]
  apply smul_eq_zero_of_right
  apply kills_degenerate f u norm
  have x := atLeast_letter (m U)
  have y := (atLeast_mul (atLeast_mul (supported_word (k:=k) (P := fun v => l.length ≤ v.length)
      (w:=l) (by rfl)) x) (supported_word (P := fun v => r.length ≤ v.length) (w:=r) (by rfl)))
  have len : 2 ≤ l.length + 1 + r.length := by
    rcases kept with hl | hr
    · have pos := List.length_pos_of_mem hl
      omega
    · have pos := List.length_pos_of_mem hr
      omega
  have mark : word (k:=k) l * letter (m U) * word r ∈ Supported k (fun w => u ∈ w) := by
    rcases kept with hl | hr
    · exact supported_mul (supported_mul (supported_word hl) (supported_any _) (R:=fun w => u ∈ w)
          (fun _ _ h _ => List.mem_append_left _ h)) (supported_any _)
          (fun _ _ h _ => List.mem_append_left _ h)
    · exact supported_mul (supported_any _) (supported_word hr)
          (fun _ _ _ h => List.mem_append_right _ h)
  exact supported_inter mark (atLeast_mono y len)


private theorem taylor_nonempty (f : List A → Letters k B) (w : List A) (h : w ≠ []) :
    taylor f (word w) = f w := by
  rw [taylor_word]
  cases w with
  | nil => exact (h rfl).elim
  | cons a l => rfl

private theorem split_left_tag {L R : List A} {l r : List (Option A)} {a : A}
    (e : l ++ [some a,none] ++ r = tagged L R) :
    l ++ [some a] = L.map some ∧ r = R.map some := by
  apply split_tag
  simpa [List.append_assoc] using e

private theorem split_right_tag {L R : List A} {l r : List (Option A)} {a : A}
    (e : l ++ [none,some a] ++ r = tagged L R) :
    l = L.map some ∧ some a :: r = R.map some := by
  apply split_tag
  simpa [List.append_assoc] using e

private def leftHit : List (Option A) → Bool
  | [some _,none] => true
  | _ => false

private def rightHit : List (Option A) → Bool
  | [none,some _] => true
  | _ => false

private theorem leftHit_read {w : List (Option A)} (h : leftHit w) :
    ∃ a, w = [some a,none] := by
  unfold leftHit at h
  split at h
  · rename_i a
    exact ⟨a,rfl⟩
  · simp at h

private theorem rightHit_read {w : List (Option A)} (h : rightHit w) :
    ∃ a, w = [none,some a] := by
  unfold rightHit at h
  split at h
  · rename_i a
    exact ⟨a,rfl⟩
  · simp at h

private theorem noncrossing {L R : List A} {l U r : List (Option A)}
    (e : l ++ U ++ r = tagged L R) (ne : none ∉ U) : none ∈ l ∨ none ∈ r := by
  have h : none ∈ l ++ U ++ r := e.symm ▸ tag_hit L R
  simpa [List.mem_append,ne] using h

private theorem source_site (f : List A → Letters k B) (g : A → ℤ)
    (m : List A → Letters k A) (u : A) (norm : Normalized u f) (hm : UnitOps g u m)
    (L R : List A) {l U r : List (Option A)} (hp : (l,U,r) ∈ insertionSites (tagged L R)) :
    taylor f (insertAt g m (erase u l,erase u U,erase u r)) =
      (if leftHit U then koszulSign k (degree g L) • f (L++R) else 0) +
        (if rightHit U then -(koszulSign k (degree g L) • f (L++R)) else 0) := by
  obtain ⟨flat,pe⟩ := mem_insertionSites.mp hp
  cases U with
  | nil => exact (pe rfl).elim
  | cons x d =>
    cases d with
    | nil => simp [insertAt,hm.unary_zero,leftHit,rightHit]
    | cons y d =>
      cases d with
      | nil =>
        cases x with
        | none =>
          cases y with
          | none => exact (no_double_tag (by simpa [List.append_assoc] using flat :
              l ++ none :: none :: r = tagged L R)).elim
          | some a =>
            obtain ⟨p,s⟩ := split_right_tag flat
            have er : a :: erase u r = R := by simpa using congrArg (erase u) s
            have el : erase u l = L := by rw [p,erase_some]
            simp only [insertAt,leftHit,rightHit,Bool.false_eq_true,if_false,if_true,zero_add,
              erase_cons,erase_nil,Option.getD_none,Option.getD_some,hm.unit_left,map_neg,neg_mul,
              mul_neg,map_smul,letter_single,one_smul]
            rw [← word_append, ← word_append,List.append_assoc]
            have e : erase u l ++ ([a] ++ erase u r) = L ++ R := by simp [el,← er]
            rw [e,taylor_nonempty]
            · simp [el]
            · rw [← er]; simp
        | some a =>
          cases y with
          | none =>
            obtain ⟨p,s⟩ := split_left_tag flat
            have ep : erase u l ++ [a] = L := by simpa using congrArg (erase u) p
            have er : erase u r = R := by rw [s,erase_some]
            simp only [insertAt,leftHit,rightHit,Bool.false_eq_true,if_false,if_true,add_zero,
              erase_cons,erase_nil,Option.getD_none,Option.getD_some,hm.unit_right,map_smul,
              letter_single,one_smul,mul_smul_comm,smul_mul_assoc,smul_smul]
            rw [← word_append, ← word_append,ep,er,taylor_nonempty]
            · rw [← koszulSign_add]
              have dmg := congrArg (degree g) ep
              simp [degree] at dmg
              simp only [degree] at *
              rw [dmg]
            · rw [← ep]; simp
          | some b =>
            have sides := noncrossing flat (by simp)
            simpa [leftHit,rightHit] using source_piece_non_crossing f g m u norm
              (erase u l) (erase u [some a,some b]) (erase u r)
              (sides.imp (hit_erase u) (hit_erase u))
      | cons z d =>
        by_cases hit : none ∈ x::y::z::d
        · have e : m (erase u (x::y::z::d)) = 0 :=
            hm.higher_zero _ (hit_erase u hit) (by simp)
          simp only [leftHit,rightHit,insertAt,e,map_zero,mul_zero,zero_mul,smul_zero,
            Bool.false_eq_true,if_false,add_zero]
        · simpa [leftHit,rightHit] using source_piece_non_crossing f g m u norm
            (erase u l) (erase u (x::y::z::d)) (erase u r)
            ((noncrossing flat hit).imp (hit_erase u) (hit_erase u))

private theorem append_singleton_inj {l r : List A} {a b : A} (e : l++[a] = r++[b]) :
    l = r ∧ a = b := by
  have len : l.length = r.length := by simpa using congrArg List.length e
  obtain ⟨p,s⟩ := List.append_inj e len
  exact ⟨p,by simpa using s⟩

private theorem left_site_unique {L R : List A} {p q : ThreePieces (Option A)}
    (hp : p ∈ insertionSites (tagged L R)) (hq : q ∈ insertionSites (tagged L R))
    (ep : leftHit p.2.1) (eq : leftHit q.2.1) : p = q := by
  obtain ⟨l,U,r⟩ := p
  obtain ⟨l',U',r'⟩ := q
  obtain ⟨a,rfl⟩ := leftHit_read ep
  obtain ⟨b,rfl⟩ := leftHit_read eq
  obtain ⟨e,s⟩ := split_left_tag (mem_insertionSites.mp hp).1
  obtain ⟨e',s'⟩ := split_left_tag (mem_insertionSites.mp hq).1
  obtain ⟨ln,ab⟩ := append_singleton_inj (e.trans e'.symm)
  have ab' : a = b := by simpa using ab
  simp [ln,ab',s,s']

private theorem right_site_unique {L R : List A} {p q : ThreePieces (Option A)}
    (hp : p ∈ insertionSites (tagged L R)) (hq : q ∈ insertionSites (tagged L R))
    (ep : rightHit p.2.1) (eq : rightHit q.2.1) : p = q := by
  obtain ⟨l,U,r⟩ := p
  obtain ⟨l',U',r'⟩ := q
  obtain ⟨a,rfl⟩ := rightHit_read ep
  obtain ⟨b,rfl⟩ := rightHit_read eq
  obtain ⟨e,s⟩ := split_right_tag (mem_insertionSites.mp hp).1
  obtain ⟨e',s'⟩ := split_right_tag (mem_insertionSites.mp hq).1
  have ab : a = b ∧ r = r' := by simpa using s.trans s'.symm
  simp [ab.1,ab.2,e,e']

private theorem sum_at_pred {I M : Type*} [AddCommMonoid M] (l : List I) (nd : l.Nodup)
    (test : I → Bool) (un : ∀ i ∈ l, ∀ j ∈ l, test i → test j → i = j)
    (z : M) :
    (l.map (fun p => if test p then z else 0)).sum =
      if l.any test then z else 0 := by
  classical
  by_cases any : l.any test = true
  · obtain ⟨i,hi,hold⟩ := List.any_eq_true.mp any
    have e : l.map (fun p => if test p then z else 0) =
        l.map (fun p => if p = i then z else 0) := by
      apply List.map_congr_left
      intro j hj
      by_cases testj : test j = true
      · simp [hold,un j hj i hi testj hold]
      · have jn : j ≠ i := fun h => testj (h.symm ▸ hold)
        simp [testj,jn]
    rw [e,unique_sum l nd i z,if_pos hi,if_pos any]
  · have e : l.map (fun p => if test p then z else 0) = l.map (fun _ => 0) := by
      apply List.map_congr_left
      intro j hj
      have no : ¬ test j = true := fun h => any (List.any_eq_true.mpr ⟨j,hj,h⟩)
      rw [if_neg no]
    simp [any,e]

private theorem left_hit_iff (L R : List A) :
    (insertionSites (tagged L R)).any (fun p => leftHit p.2.1) = !L.isEmpty := by
  by_cases e : L = []
  · subst L
    simp only [List.isEmpty_nil,Bool.not_true,Bool.eq_false_iff]
    intro hh
    obtain ⟨⟨l,U,r⟩,hp,hit⟩ := List.any_eq_true.mp hh
    obtain ⟨a,rfl⟩ := leftHit_read hit
    have he := (split_left_tag (mem_insertionSites.mp hp).1).1
    simp at he
  · have dec : ∃ l a, L = l++[a] := by
      induction L using List.reverseRecOn with
      | nil => exact (e rfl).elim
      | append_singleton l a _ => exact ⟨l,a,rfl⟩
    obtain ⟨l,a,rfl⟩ := dec
    have p : (l.map some,[some a,none],R.map some) ∈ insertionSites (tagged (l++[a]) R) :=
      mem_insertionSites.mpr ⟨by simp [tagged,List.append_assoc],by simp⟩
    have nn : (l++[a]).isEmpty = false := List.isEmpty_eq_false_iff.mpr (by simp)
    rw [nn,Bool.not_false]
    exact List.any_eq_true.mpr ⟨_,p,rfl⟩

private theorem right_hit_iff (L R : List A) :
    (insertionSites (tagged L R)).any (fun p => rightHit p.2.1) = !R.isEmpty := by
  cases R with
  | nil =>
    simp only [List.isEmpty_nil,Bool.not_true,Bool.eq_false_iff]
    intro hh
    obtain ⟨⟨l,U,r⟩,hp,hit⟩ := List.any_eq_true.mp hh
    obtain ⟨a,rfl⟩ := rightHit_read hit
    have he := (split_right_tag (mem_insertionSites.mp hp).1).2
    simp at he
  | cons a r =>
    have p : (L.map some,[none,some a],r.map some) ∈ insertionSites (tagged L (a::r)) :=
      mem_insertionSites.mpr ⟨by simp [tagged,List.append_assoc],by simp⟩
    exact List.any_eq_true.mpr ⟨_,p,rfl⟩

/-- The only terms of taylor(f) after source insertion are the
left and right binary neighbors of the distinguished unit. In the
interior their signs are opposite, even if other units occur. -/
theorem source_unit_projection (f : List A → Letters k B) (g : A → ℤ)
    (m : List A → Letters k A) (u : A) (norm : Normalized u f) (hm : UnitOps g u m)
    (L R : List A) :
    taylor f (insertionBar g m (word (L++u::R))) =
      (if !L.isEmpty then koszulSign k (degree g L) • f (L++R) else 0) +
        (if !R.isEmpty then -(koszulSign k (degree g L) • f (L++R)) else 0) := by
  rw [← erase_tagged u L R,insertionBar_word,map_list_sum,List.map_map]
  unfold erase
  rw [sites_map,List.map_map]
  have e : (insertionSites (tagged L R)).map
      ((taylor f ∘ insertAt g m) ∘ mapSite (fun a => a.getD u)) =
      (insertionSites (tagged L R)).map (fun p =>
        (if leftHit p.2.1 then koszulSign k (degree g L) • f (L++R) else 0) +
          (if rightHit p.2.1 then -(koszulSign k (degree g L) • f (L++R)) else 0)) := by
    apply List.map_congr_left
    intro ⟨l,U,r⟩ hp
    exact source_site f g m u norm hm L R hp
  rw [e,List.sum_map_add,sum_at_pred _ (insertionSites_nodup _) _ (fun i hi j hj e e' => left_site_unique hi hj e e'),
    sum_at_pred _ (insertionSites_nodup _) _ (fun i hi j hj e e' => right_site_unique hi hj e e'),left_hit_iff,right_hit_iff]

private theorem left_action (h : B → ℤ) (m : List B → Letters k B) (u : B)
    (hm : UnitOps h u m) (x : Letters k B) : taylor m (word [u] * letter x) = -x := by
  have e : (taylor m).comp ((BarMarked.leftMul (word [u])).comp letter) = -(LinearMap.id :
      Letters k B →ₗ[k] Letters k B) := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,leftMul_apply,letter_single,map_smul,
      ← word_append,taylor_word,List.singleton_append,hm.unit_left,LinearMap.neg_apply,
      LinearMap.id_apply,smul_neg,Finsupp.smul_single',mul_one]
  exact LinearMap.congr_fun e x

private theorem right_action (h : B → ℤ) (m : List B → Letters k B) (u : B)
    (hm : UnitOps h u m) (x : Letters k B) : taylor m (letter x * word [u]) = parityLetter h x := by
  have e : (taylor m).comp ((BarMarked.rightMul (word [u])).comp letter) = parityLetter h := by
    apply Finsupp.lhom_ext
    intro a r
    have v : r • (Finsupp.single a (1:k)) = Finsupp.single a r := by
      rw [Finsupp.smul_single',mul_one]
    have vGrade : ∀ b ∈ (Finsupp.single a (1:k)).support, h b = h a := fun b hb => by
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
      rfl
    rw [← v]
    simp only [LinearMap.comp_apply,rightMul_apply,letter_single,map_smul,one_smul,
      ← word_append,List.singleton_append,taylor_word,hm.unit_right,parityLetter_grade h (h a) _ vGrade]
  exact LinearMap.congr_fun e x

private theorem nonbinary_cut_killed
    (h : B → ℤ) (m : List B → Letters k B) (u' : B) (hm : UnitOps h u' m)
    (f : List A → Letters k B) (u : A) (norm : Normalized u f)
    (funit : f [u] = Finsupp.single u' 1)
    (L R : List A) {p : List (List (Option A))} (hp : p ∈ cuts (tagged L R))
    (notTwo : p.length ≠ 2) :
    taylor m (blockProduct (f ∘ erase u) p) = 0 := by
  obtain ⟨flatten,nonempty⟩ := cut_blocks hp
  obtain ⟨U,hU,hit⟩ := List.mem_flatten.mp (flatten.symm ▸ tag_hit L R)
  by_cases big : U.length ≥ 2
  · have eq : f (erase u U) = 0 := norm _ (hit_erase u hit) (by simpa using big)
    have z : blockProduct (f ∘ erase u) p = 0 := by
      unfold blockProduct
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨U,hU,by simp [Function.comp_apply,eq]⟩
    rw [z,map_zero]
  · have one : U.length = 1 := by
      have pos := List.length_pos_of_mem hit
      omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
    have ex : x = none := (List.mem_singleton.mp hit).symm
    subst x
    have marker : blockProduct (f ∘ erase u) p ∈ Supported k (fun w => u' ∈ w) :=
      product_contains_marker (f ∘ erase u) p u' ⟨[none],hU,funit⟩
    have length : blockProduct (f ∘ erase u) p ∈ Supported k (fun w => w.length = p.length) :=
      product_length _ p
    have pos := List.length_pos_of_mem hU
    apply linear_kill _ (P := fun w => u' ∈ w ∧ w.length = p.length) _
      (supported_inter marker length)
    intro w ⟨mark,len⟩
    have neq : w ≠ [] := fun e => by simp [e] at mark
    rw [taylor_nonempty _ _ neq]
    by_cases lone : p.length = 1
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (len.trans lone)
      exact hm.unary_zero a
    · exact hm.higher_zero _ mark (by omega)

private def targetLeft : List (List (Option A)) → Bool
  | [_,[none]] => true
  | _ => false

private def targetRight : List (List (Option A)) → Bool
  | [[none],_] => true
  | _ => false

private theorem targetLeft_read {p : List (List (Option A))} (e : targetLeft p) :
    ∃ l, p = [l,[none]] := by
  unfold targetLeft at e
  split at e
  · rename_i l
    exact ⟨l,rfl⟩
  · simp at e

private theorem targetRight_read {p : List (List (Option A))} (e : targetRight p) :
    ∃ r, p = [[none],r] := by
  unfold targetRight at e
  split at e
  · rename_i r
    exact ⟨r,rfl⟩
  · simp at e

private theorem target_site
    (h : B → ℤ) (g : A → ℤ) (m : List B → Letters k B) (u' : B) (hm : UnitOps h u' m)
    (f : List A → Letters k B) (u : A) (norm : Normalized u f)
    (funit : f [u] = Finsupp.single u' 1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (L R : List A) {p : List (List (Option A))} (hp : p ∈ cuts (tagged L R)) :
    taylor m (blockProduct (f ∘ erase u) p) =
      (if targetLeft p then koszulSign k (degree g L) • f (L++R) else 0) +
      (if targetRight p then -(koszulSign k (degree g L) • f (L++R)) else 0) := by
  obtain ⟨flat,noempty⟩ := cut_blocks hp
  by_cases le : targetLeft p = true
  · obtain ⟨l,rfl⟩ := targetLeft_read le
    have flat' : l++none::[] = tagged L R := by simpa using flat
    obtain ⟨e,s⟩ := split_tag flat'
    have rnil : R = [] := by simpa using s.symm
    have lnot : l ≠ [] := noempty l (by simp)
    have eL : erase u l = L := by rw [e,erase_some]
    have Lnot : L ≠ [] := fun hl => lnot (by simpa [hl] using e)
    have eR : targetRight [l,[none]] = false := by
      by_cases pos : targetRight [l,[none]] = true
      · obtain ⟨r,he⟩ := targetRight_read pos
        have hl := (List.cons.inj he).1
        exact (no_double_tag (by simpa [hl] using flat :
          [] ++ none :: none :: [] = tagged L R)).elim
      · exact Bool.eq_false_iff.mpr pos
    simp only [blockProduct_cons,blockProduct_nil,Function.comp_apply,erase_cons,erase_nil,
      Option.getD_none,funit,letter_single,one_smul,mul_one,le,eR,Bool.false_eq_true,if_false,
      if_true,add_zero,rnil,List.append_nil,eL,right_action h m u' hm]
    exact parityLetter_grade h (degree g L) _ (grade L Lnot)
  · by_cases ri : targetRight p = true
    · obtain ⟨r,rfl⟩ := targetRight_read ri
      have flat' : []++none::r = tagged L R := by simpa using flat
      obtain ⟨e,s⟩ := split_tag flat'
      have lnil : L = [] := by simpa using e.symm
      have eR : erase u r = R := by rw [s,erase_some]
      simp only [blockProduct_cons,blockProduct_nil,Function.comp_apply,erase_cons,erase_nil,
        Option.getD_none,funit,letter_single,one_smul,mul_one,le,ri,if_true,
        lnil,List.nil_append,eR,left_action h m u' hm]
      simp [degree,koszulSign]
    · rw [if_neg le,if_neg ri,add_zero]
      by_cases ht : p.length = 2
      · have two : ∃ a b, p = [a,b] := by
          cases p with
          | nil => simp at ht
          | cons a l => cases l with
            | nil => simp at ht
            | cons b l =>
              have z : l = [] := by
                apply List.eq_nil_of_length_eq_zero
                simp only [List.length_cons] at ht
                omega
              exact ⟨a,b,by simp [z]⟩
        obtain ⟨a,b,rfl⟩ := two
        have mark : none ∈ a ∨ none ∈ b := by
          have mem := (flat.symm ▸ tag_hit L R : none ∈ [a,b].flatten)
          simpa using mem
        have zero : ∀ V ∈ [a,b], none ∈ V → f (erase u V) = 0 := by
          intro V hV hnone
          have pos := List.length_pos_of_mem hnone
          by_cases len : 2 ≤ V.length
          · exact norm _ (hit_erase u hnone) (by simpa using len)
          · obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show V.length = 1 by omega)
            have ve : v = none := (List.mem_singleton.mp hnone).symm
            subst v
            rcases List.mem_cons.mp hV with hv | hv
            · subst a
              exact (ri rfl).elim
            · have ev : b = [none] := (List.mem_singleton.mp hv).symm
              subst b
              exact (le rfl).elim
        rcases mark with ha | hb
        · simp [blockProduct,zero a (by simp) ha]
        · simp [blockProduct,zero b (by simp) hb]
      · exact nonbinary_cut_killed h m u' hm f u norm funit L R hp ht

private theorem left_cut_spec {L R : List A} {p : List (List (Option A))}
    (hp : p ∈ cuts (tagged L R)) (hi : targetLeft p) :
    p = [L.map some,[none]] ∧ R = [] ∧ L ≠ [] := by
  obtain ⟨l,rfl⟩ := targetLeft_read hi
  obtain ⟨flat,nz⟩ := cut_blocks hp
  have e : l ++ none::[] = tagged L R := by simpa using flat
  obtain ⟨p,s⟩ := split_tag e
  exact ⟨by simp [p],by simpa using s.symm,fun le => nz l (by simp) (by simpa [le] using p)⟩

private theorem right_cut_spec {L R : List A} {p : List (List (Option A))}
    (hp : p ∈ cuts (tagged L R)) (hi : targetRight p) :
    p = [[none],R.map some] ∧ L = [] ∧ R ≠ [] := by
  obtain ⟨r,rfl⟩ := targetRight_read hi
  obtain ⟨flat,nz⟩ := cut_blocks hp
  have e : [] ++ none::r = tagged L R := by simpa using flat
  obtain ⟨p,s⟩ := split_tag e
  exact ⟨by simp [s],by simpa using p.symm,fun re => nz r (by simp) (by simpa [re] using s)⟩

private theorem left_cut_any (L R : List A) :
    (cuts (tagged L R)).any targetLeft = (!L.isEmpty && R.isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨_,rfl,ne⟩ := left_cut_spec hp hi
    simp [ne]
  · intro c
    have l : L ≠ [] := (List.isEmpty_eq_false_iff).mp (by simpa using (Bool.and_eq_true_iff.mp c).1)
    have r : R = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp c).2
    subst R
    refine ⟨[L.map some,[none]],cuts_exhaustive (by simp [tagged]) ?_,rfl⟩
    simpa using l

private theorem right_cut_any (L R : List A) :
    (cuts (tagged L R)).any targetRight = (L.isEmpty && !R.isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨_,rfl,ne⟩ := right_cut_spec hp hi
    simp [ne]
  · intro c
    have l : L = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp c).1
    have r : R ≠ [] := (List.isEmpty_eq_false_iff).mp (by simpa using (Bool.and_eq_true_iff.mp c).2)
    subst L
    refine ⟨[[none],R.map some],cuts_exhaustive (by simp [tagged]) ?_,rfl⟩
    simpa using r

/-- The only target cuts surviving strict unitality and projection
are the two endpoint candidates; at an interior marked unit
neither is possible. -/
theorem target_unit_projection
    (h : B → ℤ) (g : A → ℤ) (m : List B → Letters k B) (u' : B) (hm : UnitOps h u' m)
    (f : List A → Letters k B) (u : A) (norm : Normalized u f)
    (funit : f [u] = Finsupp.single u' 1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (L R : List A) :
    taylor m (expand f (word (L++u::R))) =
      (if !L.isEmpty && R.isEmpty then koszulSign k (degree g L) • f (L++R) else 0) +
        (if L.isEmpty && !R.isEmpty then -(koszulSign k (degree g L) • f (L++R)) else 0) := by
  rw [← erase_tagged u L R,expand_word,map_list_sum,List.map_map]
  unfold erase
  rw [cuts_map,List.map_map]
  have e : (cuts (tagged L R)).map ((taylor m ∘ fun p => (p.map (letter ∘ f)).prod) ∘
      List.map (List.map (fun a => a.getD u))) =
      (cuts (tagged L R)).map (fun p =>
        (if targetLeft p then koszulSign k (degree g L) • f (L++R) else 0) +
        (if targetRight p then -(koszulSign k (degree g L) • f (L++R)) else 0)) := by
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply,List.map_map]
    exact target_site h g m u' hm f u norm funit grade L R hp
  rw [e,List.sum_map_add]
  have unL : ∀ p ∈ cuts (tagged L R), ∀ q ∈ cuts (tagged L R), targetLeft p → targetLeft q → p = q :=
    fun p hp q hq ep eq => (left_cut_spec hp ep).1.trans (left_cut_spec hq eq).1.symm
  have unR : ∀ p ∈ cuts (tagged L R), ∀ q ∈ cuts (tagged L R), targetRight p → targetRight q → p = q :=
    fun p hp q hq ep eq => (right_cut_spec hp ep).1.trans (right_cut_spec hq eq).1.symm
  rw [sum_at_pred _ (cuts_nodup _) _ unL,sum_at_pred _ (cuts_nodup _) _ unR,
    left_cut_any,right_cut_any]

theorem corestrict_insertion (g : A → ℤ) (m : List A → Letters k A) :
    corestrict.comp (insertionBar g m) = taylor m := by
  rw [insertion_eq_marked]
  have ei : Counital (LinearMap.id : Words k A →ₗ[k] Words k A) := by
    simp only [Counital,LinearMap.comp_id]
  exact marked_corestrict rfl (parity_one g) ei (parity_counital g) m

/-- The projected error of the actual strict-unital Taylor map is
normalized. The source and target here are the signed insertion
differentials of the given minimal strictly unital operations.
No Bianchi identity or homology simplification is used. -/
theorem defect_unit_zero
    (h : B → ℤ) (g : A → ℤ)
    (b : List A → Letters k A) (b' : List B → Letters k B)
    (u : A) (u' : B) (hm : UnitOps g u b) (hm' : UnitOps h u' b')
    (f : List A → Letters k B) (funit : f [u] = Finsupp.single u' 1) (norm : Normalized u f)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w) :
    ∀ w, u ∈ w → corestrict
      (defect (expand f) (insertionBar g b) (insertionBar h b') (word w)) = 0 := by
  intro w hu
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp hu
  simp only [defect,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  change (corestrict.comp (insertionBar h b')) (expand f (word (L++u::R))) -
    (corestrict.comp (expand f)) (insertionBar g b (word (L++u::R))) = 0
  rw [corestrict_insertion,corestrict_expand,target_unit_projection h g b' u' hm'
    f u norm funit grade,source_unit_projection f g b u norm hm]
  cases L <;> cases R <;> simp

/-- The real first omitted-layer obstruction, from arbitrary odd
uncurved codifferentials with the specified minimal strict units,
inherits the normalization. -/
theorem normalized_obstruction
    (h : B → ℤ) (g : A → ℤ) (q : ℤ)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (u : A) (u' : B)
    (hm : UnitOps g u (fun w => corestrict (b (word w))))
    (hm' : UnitOps h u' (fun w => corestrict (b' (word w))))
    (odd : Odd g b) (odd' : Odd h b') (b₀ : b 1 = 0) (b₀' : b' 1 = 0)
    (f : List A → Letters k B) (funit : f [u] = Finsupp.single u' 1) (norm : Normalized u f)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w) :
    Normalized u (layerCochain h q (expand f) b b') := by
  have H := defect_unit_zero h g _ _ u u' hm hm' f funit norm grade
  rw [source_is_insertion g odd b₀,source_is_insertion h odd' b₀'] at H
  intro w mw _
  simp only [layerCochain,H w mw,map_zero]
end HigherReconstruction.BarNormalizedDefect

#print axioms HigherReconstruction.BarNormalizedDefect.source_unit_projection
#print axioms HigherReconstruction.BarNormalizedDefect.target_unit_projection
#print axioms HigherReconstruction.BarNormalizedDefect.corestrict_insertion
#print axioms HigherReconstruction.BarNormalizedDefect.defect_unit_zero
#print axioms HigherReconstruction.BarNormalizedDefect.normalized_obstruction

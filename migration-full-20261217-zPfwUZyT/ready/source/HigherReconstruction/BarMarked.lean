import HigherReconstruction.BarVariation

/-!
# A relative coderivation with one marked block

For uncurved source tensor words, extend a specified cogenerator
coefficient c by summing G(L)·letter(c(U))·F(R) over all consecutive
triples w=LUR with U nonempty. The empty input is sent to zero.
The two deconcatenation terms are proven by splitting on the left or
right of the marked output letter and reindexing actual cuts.

This is the relative cofree extension used for the defect in Lemma 4.5.
Degree and Koszul signs are supplied by F∘parity when the coefficient
has odd suspended degree. No Hochschild comparison or cocycle is
inferred merely from this construction.
-/

namespace HigherReconstruction.BarMarked

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation
open scoped TensorProduct

section TensorCuts

variable {k A : Type*} [Field k]

private theorem word_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : Words k A →ₗ[k] M} (basis : ∀ w, f (word w) = g (word w)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  have h : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have he : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [he, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change f (MonoidAlgebra.single i r) = g (MonoidAlgebra.single i r)
  rw [h, map_smul, map_smul, basis]

/-- Split a concatenation without duplicating its junction. The cut at
the junction is in the second list alone. -/
theorem splits_concat (l r : List A) :
    splits (l ++ r) =
      ((skipFinal l).map fun (p,q) => (p, q ++ r)) ++
      ((splits r).map fun (p,q) => (l ++ p,q)) := by
  induction l with
  | nil =>
    simp only [List.nil_append, skipFinal, List.map_nil]
    have e : (fun (p : List A × List A) => (p.1,p.2)) = id := by
      funext p
      cases p
      rfl
    change splits r = (splits r).map (fun p => (p.1,p.2))
    rw [e, List.map_id]
  | cons a l ih =>
    simp only [List.cons_append, splits, ih, List.map_append, List.map_map,
      skipFinal, List.map_cons]
    rfl

abbrev Biwords (k A : Type*) [Field k] := Words k A ⊗[k] Words k A

noncomputable def leftMul (x : Words k A) : Words k A →ₗ[k] Words k A :=
  LinearMap.mul k (Words k A) x

noncomputable def rightMul (x : Words k A) : Words k A →ₗ[k] Words k A :=
  (LinearMap.mul k (Words k A)).flip x

@[simp] theorem leftMul_apply (x y : Words k A) : leftMul x y = x*y := rfl
@[simp] theorem rightMul_apply (x y : Words k A) : rightMul x y = y*x := rfl

noncomputable def cutL (x : Words k A) : Biwords k A →ₗ[k] Biwords k A :=
  TensorProduct.map (leftMul x) LinearMap.id

noncomputable def cutR (y : Words k A) : Biwords k A →ₗ[k] Biwords k A :=
  TensorProduct.map LinearMap.id (rightMul y)

theorem cutL_word (x : Words k A) (l r : List A) :
    cutL x (word l ⊗ₜ[k] word r) = (x*word l) ⊗ₜ[k] word r := by
  simp [cutL, TensorProduct.map_tmul]

theorem cutR_word (y : Words k A) (l r : List A) :
    cutR y (word l ⊗ₜ[k] word r) = word l ⊗ₜ[k] (word r*y) := by
  simp [cutR, TensorProduct.map_tmul]

private theorem deconcat_mul_words (l r : List A) :
    deconcat (word (k:=k) l * word r) =
      cutR (word r) (deconcat (word l)) + cutL (word l) (deconcat (word r)) -
        word l ⊗ₜ[k] word r := by
  let V := fun p : List A × List A => (word p.1 : Words k A) ⊗ₜ[k] (word p.2 : Words k A)
  let x := ((skipFinal l).map fun p => V (p.1,p.2 ++ r)).sum
  let y := ((splits r).map fun p => V (l ++ p.1,p.2)).sum
  have h₀ : deconcat (word (k:=k) l * word r) = x + y := by
    rw [← word_append, deconcat_word, splits_concat, List.map_append, List.sum_append]
    simp only [x, y, V, List.map_map]
    rfl
  have h₁ : cutR (word (k:=k) r) (deconcat (word l)) = x + V (l,r) := by
    rw [deconcat_word, splits_skipFinal l, List.map_append, List.sum_append, map_add,
      map_list_sum, List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, word_nil]
    congr 1
    · apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨p,q⟩ _
      simp only [Function.comp_apply, cutR_word, V, word_append]
    · simp [cutR, V, TensorProduct.map_tmul]
  have h₂ : cutL (word (k:=k) l) (deconcat (word r)) = y := by
    rw [deconcat_word, map_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ⟨p,q⟩ _
    simp only [Function.comp_apply, cutL_word, V, word_append]
  rw [h₀,h₁,h₂]
  change x + y = x + V (l,r) + y - V (l,r)
  abel

/-- Deconcatenating x*y includes a duplicated junction if the two
terms deconcatenate x and y independently. Subtract it once. -/
theorem deconcat_mul (x y : Words k A) :
    deconcat (x*y) = cutR y (deconcat x) + cutL x (deconcat y) - x ⊗ₜ[k] y := by
  let L : Words k A →ₗ[k] Biwords k A →ₗ[k] Biwords k A :=
    ((TensorProduct.mapBilinear k _ _ _ _).flip LinearMap.id).comp (LinearMap.mul k (Words k A))
  let R : Words k A →ₗ[k] Biwords k A →ₗ[k] Biwords k A :=
    ((TensorProduct.mapBilinear k _ _ _ _) LinearMap.id).comp (LinearMap.mul k (Words k A)).flip
  let T : Words k A →ₗ[k] Words k A →ₗ[k] Biwords k A :=
    TensorProduct.mk k (Words k A) (Words k A)
  let M : Words k A →ₗ[k] Words k A →ₗ[k] Biwords k A :=
    (LinearMap.mul k (Words k A)).compr₂ deconcat + T
  let N : Words k A →ₗ[k] Words k A →ₗ[k] Biwords k A :=
    R.flip.comp deconcat + L.compl₂ deconcat
  have h : M = N := by
    apply word_ext
    intro l
    apply word_ext
    intro r
    have lmap : L (word l) = cutL (word l) := by
      simp only [L, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mapBilinear_apply,
        cutL, leftMul]
    have rmap : R (word r) = cutR (word r) := by
      simp only [R, LinearMap.comp_apply, TensorProduct.mapBilinear_apply, cutR, rightMul]
    simp only [M, N, T, LinearMap.compr₂_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.compl₂_apply, TensorProduct.mk_apply,
      lmap, rmap]
    have e := deconcat_mul_words (k:=k) l r
    exact eq_sub_iff_add_eq.mp e
  have he := congrArg (fun e : Words k A →ₗ[k] Words k A →ₗ[k] Biwords k A => e x y) h
  simp only [M,N,T,L,R,LinearMap.compr₂_apply, LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.flip_apply, LinearMap.compl₂_apply, TensorProduct.mk_apply,
    TensorProduct.mapBilinear_apply,cutL,cutR,leftMul,rightMul] at he ⊢
  exact eq_sub_of_add_eq he

theorem deconcat_letter (v : Letters k A) :
    deconcat (letter v) = (1 : Words k A) ⊗ₜ[k] letter v + letter v ⊗ₜ[k] 1 := by
  have h := deconcat_letter_mul v (1 : Words k A)
  simp only [mul_one, deconcat_one, TensorProduct.map_tmul, LinearMap.id_apply] at h
  change deconcat (letter v) = 1 ⊗ₜ[k] letter v + (letter v * 1) ⊗ₜ[k] 1 at h
  simpa only [mul_one] using h

private theorem cutR_comp (u v : Words k A) : (cutR v).comp (cutR u) = cutR (u*v) := by
  apply TensorProduct.ext'
  intro x y
  simp only [cutR,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,rightMul_apply,
    mul_assoc]

/-- A cut cannot split the marked output letter. The two summands
cut before it (including the cut immediately before) or after it
(including the cut immediately after). There is no double-counted
junction here. -/
theorem deconcat_marked (x y : Words k A) (m : Letters k A) :
    deconcat (x * letter m * y) =
      cutR (letter m * y) (deconcat x) + cutL (x * letter m) (deconcat y) := by
  rw [deconcat_mul, deconcat_mul x (letter m), deconcat_letter]
  simp only [map_add,map_sub,cutR,cutL,TensorProduct.map_tmul,LinearMap.id_apply,
    leftMul_apply,rightMul_apply,one_mul,mul_one]
  have h := LinearMap.congr_fun (cutR_comp (letter m) y) (deconcat x)
  simp only [cutR, LinearMap.comp_apply] at h
  rw [h]
  abel

end TensorCuts


/-! ## A cut on either side of the marked output. -/

section Reindex

variable {A : Type*}

abbrev FourPieces (A : Type*) := List A × List A × List A × List A

/-- Mark U first and then split the left prefix. -/
def splitPrefix (w : List A) : List (FourPieces A) :=
  (insertionSites w).flatMap fun p =>
    (splits p.1).map (fun s => (s.1,s.2,p.2.1,p.2.2))

/-- Take a cut first, then mark U in the right suffix. -/
def cutThenMarkRight (w : List A) : List (FourPieces A) :=
  (splits w).flatMap fun p =>
    (insertionSites p.2).map (fun s => (p.1,s.1,s.2.1,s.2.2))

/-- Mark U first and then split the right suffix. -/
def splitSuffix (w : List A) : List (FourPieces A) :=
  (insertionSites w).flatMap fun p =>
    (splits p.2.2).map (fun s => (p.1,p.2.1,s.1,s.2))

/-- Take a cut first, then mark U in the left prefix. -/
def cutThenMarkLeft (w : List A) : List (FourPieces A) :=
  (splits w).flatMap fun p =>
    (insertionSites p.1).map (fun s => (s.1,s.2.1,s.2.2,p.2))

private theorem encoded_nodup {I J V : Type*} {outer : List I} (inner : I → List J)
    (make : I → J → V) (recover : V → I × J) (h₀ : outer.Nodup)
    (h₁ : ∀ i ∈ outer, (inner i).Nodup)
    (inv : ∀ i ∈ outer, ∀ j ∈ inner i, recover (make i j) = (i,j)) :
    (outer.flatMap fun i => (inner i).map (make i)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨?_, h₀.imp_of_mem ?_⟩
  · intro i hi
    apply (h₁ i hi).map_on
    intro j hj j' hj' e
    exact (Prod.mk.inj ((inv i hi j hj).symm.trans
      ((congrArg recover e).trans (inv i hi j' hj')))).2
  · intro i i' hi hi' ne
    change ((inner i).map (make i)).Disjoint ((inner i').map (make i'))
    apply List.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j',hj',eq⟩ := List.mem_map.mp hx'
    exact ne (Prod.mk.inj ((inv i hi j hj).symm.trans
      ((congrArg recover eq.symm).trans (inv i' hi' j' hj')))).1

theorem splitPrefix_nodup (w : List A) : (splitPrefix w).Nodup := by
  apply encoded_nodup
    (fun (p : ThreePieces A) => splits p.1)
    (fun p s => (s.1,s.2,p.2.1,p.2.2))
    (fun (u,v,m,r) => ((u++v,m,r),(u,v)))
    (insertionSites_nodup w) (fun l _ => splits_nodup l.1)
  intro ⟨l,m,r⟩ _ ⟨u,v⟩ hv
  have eq := mem_splits.mp hv
  simp [eq]

theorem splitSuffix_nodup (w : List A) : (splitSuffix w).Nodup := by
  apply encoded_nodup
    (fun (p : ThreePieces A) => splits p.2.2)
    (fun p s => (p.1,p.2.1,s.1,s.2))
    (fun (l,m,u,v) => ((l,m,u++v),(u,v)))
    (insertionSites_nodup w) (fun l _ => splits_nodup l.2.2)
  intro ⟨l,m,r⟩ _ ⟨u,v⟩ hv
  have eq := mem_splits.mp hv
  simp [eq]

theorem cutThenMarkRight_nodup (w : List A) : (cutThenMarkRight w).Nodup := by
  apply encoded_nodup
    (fun (p : List A × List A) => insertionSites p.2)
    (fun p s => (p.1,s.1,s.2.1,s.2.2))
    (fun (u,v,m,r) => ((u,v++m++r),(v,m,r)))
    (splits_nodup w) (fun l _ => insertionSites_nodup l.2)
  intro ⟨u,s⟩ _ ⟨v,m,r⟩ hv
  have eq := (mem_insertionSites.mp hv).1
  simp [eq]

theorem cutThenMarkLeft_nodup (w : List A) : (cutThenMarkLeft w).Nodup := by
  apply encoded_nodup
    (fun (p : List A × List A) => insertionSites p.1)
    (fun p s => (s.1,s.2.1,s.2.2,p.2))
    (fun (l,m,u,v) => ((l++m++u,v),(l,m,u)))
    (splits_nodup w) (fun l _ => insertionSites_nodup l.1)
  intro ⟨s,v⟩ _ ⟨l,m,u⟩ hv
  have eq := (mem_insertionSites.mp hv).1
  simp [eq]

theorem mem_splitPrefix {w u v m r : List A} :
    (u,v,m,r) ∈ splitPrefix w ↔ u++v++m++r=w ∧ m ≠ [] := by
  constructor
  · intro e
    obtain ⟨⟨l,m',r'⟩, hl, hm⟩ := List.mem_flatMap.mp e
    obtain ⟨⟨u',v'⟩, hs, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hl, hn⟩ := mem_insertionSites.mp hl
    rw [mem_splits.mp hs]
    exact ⟨hl,hn⟩
  · rintro ⟨e,hn⟩
    exact List.mem_flatMap.mpr ⟨(u++v,m,r), mem_insertionSites.mpr ⟨e,hn⟩,
      List.mem_map.mpr ⟨(u,v), mem_splits.mpr rfl, rfl⟩⟩

theorem mem_cutThenMarkRight {w u v m r : List A} :
    (u,v,m,r) ∈ cutThenMarkRight w ↔ u++v++m++r=w ∧ m ≠ [] := by
  constructor
  · intro e
    obtain ⟨⟨l,s⟩, hl, hm⟩ := List.mem_flatMap.mp e
    obtain ⟨⟨v',m',r'⟩, hs, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hs,hn⟩ := mem_insertionSites.mp hs
    exact ⟨by simpa only [List.append_assoc] using
      (congrArg (List.append l) hs).trans (mem_splits.mp hl), hn⟩
  · rintro ⟨e,hn⟩
    exact List.mem_flatMap.mpr ⟨(u,v++m++r), mem_splits.mpr (by simpa [List.append_assoc] using e),
      List.mem_map.mpr ⟨(v,m,r), mem_insertionSites.mpr ⟨rfl,hn⟩, rfl⟩⟩

theorem mem_splitSuffix {w l m u v : List A} :
    (l,m,u,v) ∈ splitSuffix w ↔ l++m++u++v=w ∧ m ≠ [] := by
  constructor
  · intro e
    obtain ⟨⟨l',m',r⟩, hl, hm⟩ := List.mem_flatMap.mp e
    obtain ⟨⟨u',v'⟩, hs, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hl, hn⟩ := mem_insertionSites.mp hl
    exact ⟨by rw [List.append_assoc, mem_splits.mp hs, hl],hn⟩
  · rintro ⟨e,hn⟩
    exact List.mem_flatMap.mpr
      ⟨(l,m,u++v), mem_insertionSites.mpr ⟨by simpa [List.append_assoc] using e,hn⟩,
        List.mem_map.mpr ⟨(u,v), mem_splits.mpr rfl, rfl⟩⟩

theorem mem_cutThenMarkLeft {w l m u v : List A} :
    (l,m,u,v) ∈ cutThenMarkLeft w ↔ l++m++u++v=w ∧ m ≠ [] := by
  constructor
  · intro e
    obtain ⟨⟨s,r⟩, hl, hm⟩ := List.mem_flatMap.mp e
    obtain ⟨⟨l',m',u'⟩, hs, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hs,hn⟩ := mem_insertionSites.mp hs
    exact ⟨by rw [hs, mem_splits.mp hl],hn⟩
  · rintro ⟨e,hn⟩
    exact List.mem_flatMap.mpr ⟨(l++m++u,v), mem_splits.mpr e,
      List.mem_map.mpr ⟨(l,m,u), mem_insertionSites.mpr ⟨rfl,hn⟩, rfl⟩⟩

theorem splitPrefix_perm (w : List A) : (splitPrefix w).Perm (cutThenMarkRight w) := by
  apply (List.perm_ext_iff_of_nodup (splitPrefix_nodup w) (cutThenMarkRight_nodup w)).mpr
  intro ⟨u,v,m,r⟩
  rw [mem_splitPrefix, mem_cutThenMarkRight]

theorem splitSuffix_perm (w : List A) : (splitSuffix w).Perm (cutThenMarkLeft w) := by
  apply (List.perm_ext_iff_of_nodup (splitSuffix_nodup w) (cutThenMarkLeft_nodup w)).mpr
  intro ⟨l,m,u,v⟩
  rw [mem_splitSuffix, mem_cutThenMarkLeft]

end Reindex


/-! ## The actual relative coderivation. -/

section Mark

variable {k A B : Type*} [Field k]

noncomputable def markAt (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B)
    (p : ThreePieces A) : Words k B :=
  G (word p.1) * letter (c p.2.1) * F (word p.2.2)

/-- Relative extension from a marked nonempty block. No map on the
other blocks is changed by c. -/
noncomputable def marked (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B) :
    Words k A →ₗ[k] Words k B :=
  Finsupp.linearCombination k fun i => ((insertionSites (FreeMonoid.toList i)).map (markAt F G c)).sum

theorem marked_word (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B) (w : List A) :
    marked F G c (word w) = ((insertionSites w).map (markAt F G c)).sum := by
  let v : FreeMonoid A → Words k B :=
    fun i => ((insertionSites (FreeMonoid.toList i)).map (markAt F G c)).sum
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)

theorem marked_one (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B) :
    marked F G c 1 = 0 := by
  rw [← word_nil, marked_word]
  rfl

-- Avoid an assumed cofree universal property throughout the following proof.
def Coal (F : Words k A →ₗ[k] Words k B) : Prop :=
  deconcat.comp F = (TensorProduct.map F F).comp deconcat

theorem Coal.apply {F : Words k A →ₗ[k] Words k B} (h : Coal F) (x : Words k A) :
    deconcat (F x) = TensorProduct.map F F (deconcat x) :=
  LinearMap.congr_fun h x

private noncomputable def termPrefix (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B)
    (p : FourPieces A) : Biwords k B :=
  G (word p.1) ⊗ₜ[k] (G (word p.2.1) * letter (c p.2.2.1) * F (word p.2.2.2))

private noncomputable def termSuffix (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B)
    (p : FourPieces A) : Biwords k B :=
  (G (word p.1) * letter (c p.2.1) * F (word p.2.2.1)) ⊗ₜ[k] F (word p.2.2.2)

private theorem sum_flatmap {I J V : Type*} [AddMonoid V] (l : List I) (f : I → List J) (v : J → V) :
    ((l.flatMap f).map v).sum = (l.map fun i => ((f i).map v).sum).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem cut_prefix_at {F G : Words k A →ₗ[k] Words k B} (cg : Coal G)
    (c : List A → Letters k B) (l m r : List A) :
    cutR (letter (c m) * F (word r)) (deconcat (G (word l))) =
      ((splits l).map fun s => termPrefix F G c (s.1,s.2,m,r)).sum := by
  rw [cg.apply, deconcat_word, map_list_sum,List.map_map,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨x,y⟩ _
  simp only [Function.comp_apply, TensorProduct.map_tmul,cutR,LinearMap.id_apply,rightMul_apply,
    termPrefix, mul_assoc]

private theorem cut_suffix_at {F G : Words k A →ₗ[k] Words k B} (cf : Coal F)
    (c : List A → Letters k B) (l m r : List A) :
    cutL (G (word l) * letter (c m)) (deconcat (F (word r))) =
      ((splits r).map fun s => termSuffix F G c (l,m,s.1,s.2)).sum := by
  rw [cf.apply,deconcat_word,map_list_sum,List.map_map,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨x,y⟩ _
  simp only [Function.comp_apply, TensorProduct.map_tmul,cutL,LinearMap.id_apply,leftMul_apply,termSuffix]

private theorem coproduct_mark {F G : Words k A →ₗ[k] Words k B} (cf : Coal F) (cg : Coal G)
    (c : List A → Letters k B) (w : List A) :
    deconcat (marked F G c (word w)) =
      ((splitPrefix w).map (termPrefix F G c)).sum + ((splitSuffix w).map (termSuffix F G c)).sum := by
  rw [marked_word, map_list_sum, List.map_map]
  have e : (insertionSites w).map (deconcat ∘ markAt F G c) = ((insertionSites w).map
      fun p => ((splits p.1).map fun s => termPrefix F G c (s.1,s.2,p.2.1,p.2.2)).sum +
        ((splits p.2.2).map fun s => termSuffix F G c (p.1,p.2.1,s.1,s.2)).sum) := by
    apply List.map_congr_left
    intro ⟨l,m,r⟩ _
    simp only [Function.comp_apply, markAt, deconcat_marked, cut_prefix_at cg, cut_suffix_at cf]
  rw [e, List.sum_map_add, splitPrefix, splitSuffix, sum_flatmap, sum_flatmap]
  simp only [List.map_map]
  rfl

private theorem cut_then_right (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B) (w : List A) :
    TensorProduct.map G (marked F G c) (deconcat (word w)) =
      ((cutThenMarkRight w).map (termPrefix F G c)).sum := by
  rw [deconcat_word,map_list_sum,List.map_map,cutThenMarkRight,sum_flatmap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨u,s⟩ _
  rw [Function.comp_apply,TensorProduct.map_tmul,marked_word]
  have e := map_list_sum (TensorProduct.mk k (Words k B) (Words k B) (G (word u)))
    ((insertionSites s).map (markAt F G c))
  simp only [TensorProduct.mk_apply,List.map_map] at e
  rw [e]
  simp only [List.map_map]
  rfl

private theorem cut_then_left (F G : Words k A →ₗ[k] Words k B) (c : List A → Letters k B) (w : List A) :
    TensorProduct.map (marked F G c) F (deconcat (word w)) =
      ((cutThenMarkLeft w).map (termSuffix F G c)).sum := by
  rw [deconcat_word,map_list_sum,List.map_map,cutThenMarkLeft,sum_flatmap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨s,v⟩ _
  rw [Function.comp_apply,TensorProduct.map_tmul,marked_word]
  have e := map_list_sum ((TensorProduct.mk k (Words k B) (Words k B)).flip (F (word v)))
    ((insertionSites s).map (markAt F G c))
  simp only [LinearMap.flip_apply,TensorProduct.mk_apply,List.map_map] at e
  rw [e]
  simp only [List.map_map]
  rfl

/-- Explicit existence: the marked-block sum is a true relative
coderivation, with G on the left and F on the right. -/
theorem marked_relative {F G : Words k A →ₗ[k] Words k B} (cf : Coal F) (cg : Coal G)
    (c : List A → Letters k B) : Relative F G (marked F G c) := by
  unfold Relative
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply,LinearMap.add_apply]
  rw [coproduct_mark cf cg, (splitPrefix_perm w).map (termPrefix F G c) |>.sum_eq,
    (splitSuffix_perm w).map (termSuffix F G c) |>.sum_eq, ← cut_then_right, ← cut_then_left, add_comm]

end Mark


/-! ## Reading the extension back, without an assumed universal property. -/

section Read

variable {k A B : Type*} [Field k]

private theorem counit_coeff : (counit k A).toLinearMap = coeff ([] : List A) := by
  classical
  apply word_ext
  intro w
  rw [AlgHom.toLinearMap_apply, counit_word, coeff_word]
  cases w <;> simp

def Counital (F : Words k A →ₗ[k] Words k B) : Prop :=
  (counit k B).toLinearMap.comp F = (counit k A).toLinearMap

private theorem constant_free {F : Words k A →ₗ[k] Words k B} (h : Counital F)
    {w : List A} (hn : w ≠ []) : coeff [] (F (word w)) = 0 := by
  have e := LinearMap.congr_fun h (word w)
  rw [← counit_coeff]
  change counit k B (F (word w)) = 0
  change counit k B (F (word w)) = counit k A (word w) at e
  rw [e,counit_word]
  cases w with
  | nil => exact (hn rfl).elim
  | cons a w => rfl

private theorem corestrict_letter (x : Letters k A) : corestrict (letter x) = x := by
  have h : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,letter_single,map_smul,corestrict_word,
      Finsupp.smul_single',mul_one,LinearMap.id_apply]
  exact LinearMap.congr_fun h x

def AtLeast (k : Type*) [Field k] (A : Type*) (n : ℕ) : Submodule k (Words k A) :=
  Supported k (fun w => n ≤ w.length)

theorem atLeast_mono {n m : ℕ} {x : Words k A} (hx : x ∈ AtLeast k A n) (hm : m ≤ n) :
    x ∈ AtLeast k A m := supported_imp hx fun _ h => hm.trans h

theorem atLeast_mul {n m : ℕ} {x y : Words k A} (hx : x ∈ AtLeast k A n)
    (hy : y ∈ AtLeast k A m) : x*y ∈ AtLeast k A (n+m) :=
  supported_mul hx hy fun l r hl hr => by
    change n ≤ l.length at hl
    change m ≤ r.length at hr
    rw [List.length_append]
    exact add_le_add hl hr

theorem atLeast_zero (x : Words k A) : x ∈ AtLeast k A 0 :=
  supported_imp (supported_any x) fun _ _ => Nat.zero_le _

theorem atLeast_letter (x : Letters k A) : letter x ∈ AtLeast k A 1 := by
  apply combination_mem
  intro a _
  exact supported_word (by simp)

theorem atLeast_of_constFree {x : Words k A} (const : coeff [] x = 0) :
    x ∈ AtLeast k A 1 := by
  apply (Finsupp.mem_supported k x).mpr
  intro w hw
  have h : (FreeMonoid.toList w) ≠ [] := by
    intro e
    have ne := Finsupp.mem_support_iff.mp hw
    apply ne
    have he : FreeMonoid.ofList ([] : List A) = w := by rw [← e]; rfl
    simpa only [coeff_eval,he] using const
  exact List.length_pos_iff.mpr h

theorem corestrict_atLeast_two {x : Words k A} (hx : x ∈ AtLeast k A 2) : corestrict x = 0 := by
  apply linear_kill _ (P := fun w => 2 ≤ w.length) _ hx
  intro w hw
  rw [corestrict_word]
  cases w with
  | nil => simp at hw
  | cons a r => cases r with
    | nil => simp at hw
    | cons b r => rfl

private theorem corestrict_kill_left {x y : Words k A} {m : Letters k A}
    (h : coeff [] x = 0) : corestrict (x * letter m * y) = 0 :=
  corestrict_atLeast_two (atLeast_mul (atLeast_mul (atLeast_of_constFree h) (atLeast_letter m))
    (atLeast_zero y))

private theorem corestrict_kill_right {x y : Words k A} {m : Letters k A}
    (h : coeff [] y = 0) : corestrict (x * letter m * y) = 0 := by
  rw [mul_assoc]
  exact corestrict_atLeast_two (atLeast_mul (atLeast_zero x)
    (atLeast_mul (atLeast_letter m) (atLeast_of_constFree h)))

private theorem sum_at_site {I M : Type*} [DecidableEq I] [AddMonoid M]
    (l : List I) (nodup : l.Nodup) (a : I) (x : M) :
    (l.map fun p => if p = a then x else 0).sum = if a ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons,ih hd,List.mem_cons]
    by_cases h : v = a
    · subst v
      simp [hn]
    · simp [h,Ne.symm h]

/-- Projection of the explicit relative coderivation is precisely
the chosen coefficient on nonempty words. The counital conditions
rule out contributions of positive-length flanks. -/
theorem marked_corestrict {F G : Words k A →ₗ[k] Words k B}
    (F₀ : F 1 = 1) (G₀ : G 1 = 1) (Fε : Counital F) (Gε : Counital G)
    (c : List A → Letters k B) :
    corestrict.comp (marked F G c) = taylor c := by
  classical
  apply word_ext
  intro w
  rw [LinearMap.comp_apply,taylor_word]
  cases w with
  | nil => rw [word_nil, marked_one,map_zero]
  | cons a w =>
    let v := a :: w
    let hit : ThreePieces A := ([],v,[])
    have hp : hit ∈ insertionSites v := mem_insertionSites.mpr ⟨by simp, by simp [v]⟩
    change corestrict (marked F G c (word v)) = c v
    rw [marked_word,map_list_sum,List.map_map]
    have e : (insertionSites v).map (corestrict ∘ markAt F G c) =
        (insertionSites v).map (fun p => if p = hit then c v else 0) := by
      apply List.map_congr_left
      intro ⟨l,m,r⟩ hi
      by_cases he : (l,m,r) = hit
      · rw [if_pos he, he]
        simp only [Function.comp_apply, hit, markAt, word_nil, F₀,G₀,one_mul,mul_one,corestrict_letter]
      · rw [if_neg he]
        obtain ⟨flat,_⟩ := mem_insertionSites.mp hi
        by_cases hl : l = []
        · by_cases hr : r = []
          · subst l
            subst r
            have ev : m = v := by simpa using flat
            exact (he (by rw [ev])).elim
          · exact corestrict_kill_right (constant_free Fε hr)
        · exact corestrict_kill_left (constant_free Gε hl)
    rw [e]
    have ee := sum_at_site _ (insertionSites_nodup v) hit (c v)
    by_cases h : hit ∈ insertionSites v
    · simpa [h] using ee
    · exact (h hp).elim

/-- Any genuine relative coderivation with no arity-zero part is
exactly the explicit marked-block extension of its actual corestriction. -/
theorem relative_marked {F G D : Words k A →ₗ[k] Words k B}
    (cf : Coal F) (cg : Coal G) (rel : Relative F G D)
    (F₀ : F 1 = 1) (G₀ : G 1 = 1) (Fε : Counital F) (Gε : Counital G) (D₀ : D 1 = 0) :
    marked F G (fun w => corestrict (D (word w))) = D := by
  apply Relative.ext (marked_relative cf cg _) rel F₀ G₀
  rw [marked_corestrict F₀ G₀ Fε Gε]
  apply word_ext
  intro w
  rw [taylor_word,LinearMap.comp_apply]
  cases w with
  | nil => rw [word_nil,D₀,map_zero]
  | cons a w => rfl

end Read


/-! ## The actual error uses a parity-signed left flank. -/

section Signs

variable {k A B C : Type*} [Field k]

theorem koszulSign_add (i j : ℤ) :
    koszulSign k (i+j) = koszulSign k i * koszulSign k j := by
  unfold koszulSign
  rw [Int.add_emod i j 2]
  obtain hi | hi := Int.emod_two_eq_zero_or_one i <;>
    obtain hj | hj := Int.emod_two_eq_zero_or_one j <;> simp [hi,hj]

private theorem sum_map_smul {I M : Type*} [AddCommGroup M] [Module k M]
    (l : List I) (f : I → M) (s : k) :
    (l.map fun i => s • f i).sum = s • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [smul_add,ih]

theorem parity_coal (g : A → ℤ) : Coal (parity (k:=k) g) := by
  unfold Coal
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply, parity_word,map_smul]
  rw [deconcat_word,map_list_sum,List.map_map, ← sum_map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,r⟩ hv
  rw [Function.comp_apply,TensorProduct.map_tmul,parity_word,parity_word,
    TensorProduct.tmul_smul,← TensorProduct.smul_tmul',smul_smul,
    mul_comm,← koszulSign_add,← degree_append,mem_splits.mp hv]

theorem parity_counital (g : A → ℤ) : Counital (parity (k:=k) g) := by
  unfold Counital
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,parity_word,map_smul,counit_word]
  cases w with
  | nil => simp [koszulSign,degree]
  | cons a w => simp

theorem Coal.comp {F : Words k A →ₗ[k] Words k B} {G : Words k B →ₗ[k] Words k C}
    (f : Coal F) (g : Coal G) : Coal (G.comp F) := by
  unfold Coal at *
  rw [← LinearMap.comp_assoc,g,LinearMap.comp_assoc,f, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp]

theorem Counital.comp {F : Words k A →ₗ[k] Words k B} {G : Words k B →ₗ[k] Words k C}
    (f : Counital F) (g : Counital G) : Counital (G.comp F) := by
  unfold Counital at *
  rw [← LinearMap.comp_assoc,g,f]

/-- The standard insertion operator is the marked extension;
its coderivation law, not square-zero, is automatic. -/
theorem insertion_eq_marked (g : A → ℤ) (ops : List A → Letters k A) :
    insertionBar g ops = marked LinearMap.id (parity g) ops := by
  apply word_ext
  intro w
  rw [insertionBar_word,marked_word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,m,r⟩ _
  simp only [insertAt,markAt,parity_word,LinearMap.id_apply,smul_mul_assoc]

theorem insertion_odd (g : A → ℤ) (ops : List A → Letters k A) :
    Odd g (insertionBar g ops) := by
  rw [insertion_eq_marked]
  exact marked_relative (by unfold Coal; rw [LinearMap.comp_id,TensorProduct.map_id,LinearMap.id_comp])
    (parity_coal g) ops

/-- Reconstruct the original uncurved error by its actual projection
and the parity-signed marked-block extension. -/
theorem defect_marked (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fgrade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {b : Words k A →ₗ[k] Words k A} {b' : Words k B →ₗ[k] Words k B}
    (odd : Odd g b) (odd' : Odd h b') (b₀ : b 1 = 0) (b₀' : b' 1 = 0) :
    marked (expand f) ((expand f).comp (parity g))
      (fun w => corestrict (defect (expand f) b b' (word w))) = defect (expand f) b b' := by
  have cf : Coal (expand f) := expand_is_coalgebra f
  have fc : Counital (expand f) := expand_preserves_counit f
  have f₀ : expand f 1 = 1 := expand_empty f
  have g₀ : ((expand f).comp (parity g)) 1 = 1 := by rw [LinearMap.comp_apply,parity_one,f₀]
  apply relative_marked cf ((parity_coal g).comp cf) (defect_relative f g h fgrade odd odd')
    f₀ g₀ fc ((parity_counital g).comp fc)
  simp only [defect,LinearMap.sub_apply,LinearMap.comp_apply,f₀,b₀,b₀',map_zero,sub_self]

/-- Lower cancellation ensures the full projected error lives in the
omitted layer. No extra lost coordinate is used by the extension. -/
theorem omitted_corestrict {D : Words k A →ₗ[k] Words k B} (keep : B → Bool)
    (lower : (diagonal (select keep)).toLinearMap.comp D = 0)
    (w : List A) :
    select (fun a => !(keep a)) (corestrict (D (word w))) = corestrict (D (word w)) := by
  have retained : (select keep).comp (corestrict.comp D) = 0 := by
    rw [← LinearMap.comp_assoc,← corestrict_diagonal,LinearMap.comp_assoc,lower,LinearMap.comp_zero]
  have hz : select keep (corestrict (D (word w))) = 0 := LinearMap.congr_fun retained (word w)
  have e := LinearMap.congr_fun (select_complement (k:=k) keep) (corestrict (D (word w)))
  simpa only [LinearMap.add_apply,LinearMap.id_apply,hz,zero_add] using e

theorem defect_marked_new_layer (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fgrade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {b : Words k A →ₗ[k] Words k A} {b' : Words k B →ₗ[k] Words k B}
    (odd : Odd g b) (odd' : Odd h b') (b₀ : b 1 = 0) (b₀' : b' 1 = 0)
    (keep : B → Bool) (lower : (diagonal (select keep)).toLinearMap.comp (defect (expand f) b b') = 0) :
    marked (expand f) ((expand f).comp (parity g))
      (fun w => select (fun a => !(keep a)) (corestrict (defect (expand f) b b' (word w)))) =
        defect (expand f) b b' := by
  have eq := funext (omitted_corestrict keep lower)
  rw [eq,defect_marked f g h fgrade odd odd' b₀ b₀']

end Signs


/-! ## Two-site sign control. -/

section Control

variable {k : Type*} [Field k]

def testGrade : Bool → ℤ
  | false => -3
  | true => -2

noncomputable def testSeed : List Bool → Letters k Bool
  | [false] => Finsupp.single true 1
  | _ => 0

/-- Both possible marked sites actually contribute. In the second
term the left prefix has negative odd suspended degree, even though
all output words have the same length. -/
theorem marked_sign_control :
    marked (LinearMap.id : Words k Bool →ₗ[k] Words k Bool) (parity testGrade) testSeed
      (word [false,false]) = word [true,false] - word [false,true] := by
  have sites : insertionSites [false,false] =
      [([], [false], [false]), ([],[false,false],[]), ([false],[false],[])] := rfl
  have c₁ : letter (testSeed (k:=k) [false]) = word [true] := by
    change letter (Finsupp.single true (1:k)) = word [true]
    rw [letter_single,one_smul]
  have c₂ : letter (testSeed (k:=k) [false,false]) = 0 := by
    change letter (0 : Letters k Bool) = 0
    rw [map_zero]
  have p₀ : parity testGrade (1 : Words k Bool) = 1 := parity_one testGrade
  have p₁ : parity testGrade (word (k:=k) [false]) = -word [false] := by
    rw [parity_word]
    simp [testGrade,degree,koszulSign]
  rw [marked_word,sites]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,markAt,LinearMap.id_apply,
    p₀,p₁,c₁,c₂,word_nil,one_mul,mul_zero,mul_one,neg_mul,add_zero,zero_add,
    ← word_append,sub_eq_add_neg]
  rfl

end Control

#print axioms splits_concat
#print axioms deconcat_mul
#print axioms deconcat_marked
#print axioms splitPrefix_perm
#print axioms splitSuffix_perm
#print axioms marked_word
#print axioms marked_relative
#print axioms marked_corestrict
#print axioms relative_marked
#print axioms koszulSign_add
#print axioms parity_coal
#print axioms parity_counital
#print axioms insertion_odd
#print axioms defect_marked
#print axioms omitted_corestrict
#print axioms defect_marked_new_layer
#print axioms marked_sign_control

end HigherReconstruction.BarMarked


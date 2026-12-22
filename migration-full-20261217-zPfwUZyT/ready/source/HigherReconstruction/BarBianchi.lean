import HigherReconstruction.BarMarked

/-!
# The §4.5 obstruction is a cocycle in suspended bar coordinates

Bianchi for the actual signed defect is projected through its actual
marked-block relative extension. Degree bounds leave just the two
binary endpoint actions and the source insertion term. This file uses
the suspended grading |s x| = |x|−1.
-/

namespace HigherReconstruction.BarBianchi

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked

variable {k A B : Type*} [Field k]

/-- For the actual defect (not a formal independent error variable),
the two cross terms cancel exactly. -/
theorem bianchi (F : Words k A →ₗ[k] Words k B)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (sq : b.comp b = 0) (sq' : b'.comp b' = 0) :
    b'.comp (defect F b b') + (defect F b b').comp b = 0 := by
  unfold defect
  rw [LinearMap.comp_sub, LinearMap.sub_comp]
  have h₀ : b'.comp (b'.comp F) = 0 := by
    rw [← LinearMap.comp_assoc, sq', LinearMap.zero_comp]
  have h₁ : (F.comp b).comp b = 0 := by
    rw [LinearMap.comp_assoc, sq, LinearMap.comp_zero]
  rw [h₀, h₁, LinearMap.comp_assoc]
  abel

private theorem minus_one_sign : koszulSign k (-1) = -1 := by
  unfold koszulSign
  rw [if_neg (by decide)]

private theorem hom_below {h : B → ℤ} {i j : ℤ} {x : Words k B}
    (hx : x ∈ Homogeneous k h i) (le : i ≤ j) : x ∈ Below k h j := by
  apply (Finsupp.mem_supported k x).mpr
  intro a ha
  have e := (Finsupp.mem_supported k x).mp hx ha
  change degree h (FreeMonoid.toList a) = i at e
  exact e.le.trans le

private theorem nonempty_le (g : A → ℤ) (all : ∀ a, g a ≤ -1) (w : List A)
    (ne : w ≠ []) : degree g w ≤ -1 := by
  have he := degree_le_length g all w
  have hp := List.length_pos_iff.mpr ne
  omega

private theorem half_singleton (g : A → ℤ) (all : ∀ a, g a ≤ -1) (w : List A)
    (ne : w ≠ []) (hg : degree g w = -1) : ∃ a, w = [a] ∧ g a = -1 := by
  have he := degree_le_length g all w
  have hp := List.length_pos_iff.mpr ne
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
  exact ⟨a,rfl,by simpa [degree] using hg⟩

private theorem degreeZero_of_degree (h : B → ℤ) (x : Letters k B) (i : ℤ)
    (grade : ∀ a ∈ x.support, h a = i) :
    degreeZero h x = if i = -1 then x else 0 := by
  classical
  ext a
  change Finsupp.filter (fun a => decide (h a = -1) = true) x a = _
  rw [Finsupp.filter_apply]
  by_cases mem : a ∈ x.support
  · rw [grade a mem]
    by_cases hi : i = -1 <;> simp [hi]
  · have z := Finsupp.notMem_support_iff.mp mem
    by_cases hi : i = -1 <;> simp [hi,z]

/-- An expansion on a nonempty flank is entirely too low, or that
flank is a single weight −1 letter and there are no higher blocks.
In particular we do not separately assume a collapsed flank. -/
private theorem flank
    (h : B → ℤ) (q : ℤ) (bottom : ∀ a, q ≤ h a) (g : A → ℤ) (all : ∀ a, g a ≤ -1)
    (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (f : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (x : Letters k B) (top : ∀ a ∈ x.support, h a = q)
    (w : List A) (ne : w ≠ []) :
    D (expand f (word w) * letter x) = D (letter (degreeZero h (f w)) * letter x) ∧
    D (letter x * expand f (word w)) = D (letter x * letter (degreeZero h (f w))) := by
  have hdeg := nonempty_le g all w ne
  have set := degreeZero_of_degree h (f w) (degree g w) (grade w ne)
  have exg := expand_word_grade f g h grade w
  by_cases eq : degree g w = -1
  · obtain ⟨a,rfl,_⟩ := half_singleton g all w ne eq
    rw [set,if_pos eq,expand_singleton]
    exact ⟨rfl,rfl⟩
  · have bottom₂ : degree g w ≤ -2 := by omega
    have ex := hom_below exg bottom₂
    have xt := letter_below (fun a ha => (top a ha).le)
    rw [set,if_neg eq,map_zero,zero_mul,mul_zero,map_zero]
    exact ⟨low_killed h q ((-2)+q) bottom D one (by omega) (below_mul ex xt),
      low_killed h q (q+(-2)) bottom D one (by omega) (below_mul xt ex)⟩

private theorem unit_mark_killed (D : Words k B →ₗ[k] Letters k B)
    (unary : ∀ a, D (word [a]) = 0) (x : Letters k B) : D (letter x) = 0 := by
  have e : D.comp letter = 0 := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,letter_single,map_smul,unary,smul_zero,LinearMap.zero_apply]
  exact LinearMap.congr_fun e x

/-- Projection of ONE marked site, including the odd prefix sign.
If both flanks are nonempty, the result is too low. If both are
empty, minimality kills the unary target operation. -/
theorem signed_site
    (h : B → ℤ) (q : ℤ) (bottom : ∀ a, q ≤ h a) (g : A → ℤ) (all : ∀ a, g a ≤ -1)
    (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, D (word [a]) = 0)
    (f c : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ i a, a ∈ (c i).support → h a = q)
    (l m r : List A) :
    D (markAt (expand f) ((expand f).comp (parity g)) c (l,m,r)) =
    (if l.isEmpty && !r.isEmpty then
      D (letter (c m) * letter (degreeZero h (f r))) else 0) -
    (if r.isEmpty && !l.isEmpty then
      D (letter (degreeZero h (f l)) * letter (c m)) else 0) := by
  by_cases le : l = []
  · subst l
    have hF : expand f 1 = 1 := expand_empty f
    simp only [markAt,LinearMap.comp_apply,word_nil,parity_one,hF,one_mul]
    by_cases re : r = []
    · subst r
      simp [word_nil,hF,unit_mark_killed D unary]
    · have hr := (List.isEmpty_eq_false_iff).mpr re
      simpa [hr] using (flank h q bottom g all D one f grade (c m) (top m) r re).2
  · by_cases re : r = []
    · subst r
      have hF : expand f 1 = 1 := expand_empty f
      have hl := (List.isEmpty_eq_false_iff).mpr le
      simp only [markAt,LinearMap.comp_apply,parity_word,word_nil,hF,mul_one,map_smul,
        smul_mul_assoc,hl,Bool.false_and,List.isEmpty_nil,Bool.not_false,Bool.and_self,
        Bool.false_eq_true,if_false,if_true,zero_sub]
      rw [(flank h q bottom g all D one f grade (c m) (top m) l le).1]
      by_cases ld : degree g l = -1
      · rw [ld,minus_one_sign,neg_one_smul]
      · rw [degreeZero_of_degree h (f l) (degree g l) (grade l le),if_neg ld]
        simp
    · have hl := (List.isEmpty_eq_false_iff).mpr le
      have hr := (List.isEmpty_eq_false_iff).mpr re
      have fL := hom_below (expand_word_grade f g h grade l) (nonempty_le g all l le)
      have fR := hom_below (expand_word_grade f g h grade r) (nonempty_le g all r re)
      have x := letter_below (fun a ha => (top m a ha).le)
      have yz := below_mul (below_mul fL x) fR
      have hz := low_killed h q ((-1)+q+(-1)) bottom D one (by omega) yz
      simp only [markAt,LinearMap.comp_apply,parity_word,map_smul,smul_mul_assoc]
      simp [hz,hl,hr]


section Reindex

variable {I M : Type*} [AddCommMonoid M]

private theorem sum_filter (l : List I) (p : I → Bool) (a : I → M) :
    ((l.filter p).map a).sum = (l.map fun x => if p x then a x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : p x <;> simp [hx,ih]

variable {X : Type*}

private def twoCuts (w : List X) : List (List (List X)) :=
  (cuts w).filter (fun p => decide (p.length = 2))

private def endpointFilter (right : Bool) (p : ThreePieces X) : Bool :=
  if right then p.1.isEmpty && !p.2.2.isEmpty else p.2.2.isEmpty && !p.1.isEmpty

private def blocks (right : Bool) (p : ThreePieces X) : List (List X) :=
  if right then [p.2.1,p.2.2] else [p.1,p.2.1]

private theorem endpoints_match (right : Bool) (w : List X) :
    (((insertionSites w).filter (endpointFilter right)).map (blocks right)).Perm (twoCuts w) := by
  refine (List.perm_ext_iff_of_nodup ?_ ((cuts_nodup w).filter _)).mpr ?_
  · apply ((insertionSites_nodup w).filter _).map_on
    intro ⟨l,m,r⟩ hx ⟨L,M,R⟩ hy e
    have K := (List.mem_filter.mp hx).2
    have K' := (List.mem_filter.mp hy).2
    cases right
    · simp [endpointFilter,List.isEmpty_iff] at K K'
      simp [blocks] at e
      rw [e.1,e.2,K.1,K'.1]
    · simp [endpointFilter,List.isEmpty_iff] at K K'
      simp [blocks] at e
      rw [K.1,K'.1,e.1,e.2]
  · intro p
    constructor
    · rintro hp
      obtain ⟨⟨l,m,r⟩,hf,he⟩ := List.mem_map.mp hp
      subst p
      obtain ⟨hs,hb⟩ := List.mem_filter.mp hf
      obtain ⟨e,ne⟩ := mem_insertionSites.mp hs
      apply List.mem_filter.mpr
      cases right
      · simp [endpointFilter,List.isEmpty_iff] at hb
        have flatten : [l,m].flatten = w := by simpa [hb.1] using e
        exact ⟨cuts_exhaustive flatten (by simpa [blocks] using And.intro hb.2 ne),by simp [blocks]⟩
      · simp [endpointFilter,List.isEmpty_iff] at hb
        have flatten : [m,r].flatten = w := by simpa [hb.1] using e
        exact ⟨cuts_exhaustive flatten (by simpa [blocks] using And.intro ne hb.2),by simp [blocks]⟩
    · rintro hp
      obtain ⟨hs,hb⟩ := List.mem_filter.mp hp
      obtain ⟨e,ne⟩ := cut_blocks hs
      have len : p.length = 2 := of_decide_eq_true hb
      have two : ∃ u v, p = [u,v] := by
        cases p with
        | nil => simp at len
        | cons u p => cases p with
          | nil => simp at len
          | cons v p =>
            have z : p.length = 0 := by simp only [List.length_cons] at len; omega
            rw [List.length_eq_zero_iff.mp z]
            exact ⟨u,v,rfl⟩
      obtain ⟨u,v,rfl⟩ := two
      have nu := ne u (by simp)
      have nv := ne v (by simp)
      have uv : u ++ v = w := by simpa using e
      apply List.mem_map.mpr
      cases right
      · refine ⟨(u,v,[]),List.mem_filter.mpr ⟨mem_insertionSites.mpr ?_,?_⟩,rfl⟩
        · exact ⟨by simpa using uv,nv⟩
        · simp [endpointFilter,nu]
      · refine ⟨([],u,v),List.mem_filter.mpr ⟨mem_insertionSites.mpr ?_,?_⟩,rfl⟩
        · exact ⟨by simpa using uv,nu⟩
        · simp [endpointFilter,nv]

private theorem sum_endpoint_reindex (right : Bool) (w : List X)
    (a : List (List X) → M) (vanish : ∀ p, p.length ≠ 2 → a p = 0) :
    ((insertionSites w).map (fun p => if endpointFilter right p then a (blocks right p) else 0)).sum =
      ((cuts w).map a).sum := by
  rw [← sum_filter]
  have e := ((endpoints_match right w).map a).sum_eq
  rw [List.map_map,Function.comp_def] at e
  rw [e,twoCuts,sum_filter]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hp : p.length = 2
  · simp [hp]
  · simp [hp,vanish p hp]

end Reindex

section Boundary

/-- Both degrees of the same signed suspended boundary use the
same maps: right endpoint, left endpoint, and source insertion.
For p = 0 this is the checked correction operator; for p = 1 it
is the projected Bianchi boundary. -/
noncomputable def suspensionBoundary (p : ℤ)
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (b : Words k A →ₗ[k] Words k A)
    (f c : List A → Letters k B) (w : List A) : Letters k B :=
  ((cuts w).map (onRight D h f c)).sum +
    koszulSign k p • ((cuts w).map (onLeft D h f c)).sum -
    koszulSign k p • taylor c (b (word w))

theorem zero_boundary_is_variation
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (b : Words k A →ₗ[k] Words k A)
    (f c : List A → Letters k B) :
    suspensionBoundary 0 D h b f c = linearized D h b f c := by
  funext w
  change suspensionBoundary 0 D h b f c w = ((cuts w).map (survivor D h f c)).sum -
    taylor c (b (word w))
  unfold suspensionBoundary
  have eq : (cuts w).map (survivor D h f c) =
      (cuts w).map (fun p => onRight D h f c p + onLeft D h f c p) := by
    apply List.map_congr_left
    intro p _
    cases p with
    | nil => simp [survivor,onRight,onLeft]
    | cons u p => cases p with
      | nil => simp [survivor,onRight,onLeft]
      | cons v p => cases p <;> simp [survivor,onRight,onLeft]
  rw [eq,List.sum_map_add]
  simp [koszulSign]

theorem projected_marked_target
    (h : B → ℤ) (q : ℤ) (bottom : ∀ a, q ≤ h a) (g : A → ℤ) (all : ∀ a, g a ≤ -1)
    (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, D (word [a]) = 0)
    (f c : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ i a, a ∈ (c i).support → h a = q)
    (w : List A) :
    D (marked (expand f) ((expand f).comp (parity g)) c (word w)) =
      ((cuts w).map (onRight D h f c)).sum - ((cuts w).map (onLeft D h f c)).sum := by
  rw [marked_word,map_list_sum,List.map_map]
  have e : (insertionSites w).map (D ∘ markAt (expand f) ((expand f).comp (parity g)) c) =
      (insertionSites w).map (fun p =>
        (if endpointFilter true p then onRight D h f c (blocks true p) else 0) -
        (if endpointFilter false p then onLeft D h f c (blocks false p) else 0)) := by
    apply List.map_congr_left
    intro ⟨l,m,r⟩ _
    simp only [Function.comp_apply,blocks,endpointFilter,ite_true,Bool.false_eq_true,ite_false,
      onRight,onLeft]
    exact signed_site h q bottom g all D one unary f c grade top l m r
  rw [e]
  have sum_sub' :
      ∀ (l : List (ThreePieces A)) (a d : ThreePieces A → Letters k B),
        (l.map (fun p => a p - d p)).sum = (l.map a).sum - (l.map d).sum := by
    intro l a d
    simp only [sub_eq_add_neg,List.sum_map_add]
    have eq : ∀ s : List (ThreePieces A), (s.map (fun p => -d p)).sum = -(s.map d).sum := by
      intro s
      induction s with
      | nil => simp
      | cons x xs ih => simp [ih, add_comm]
    rw [eq]
  rw [sum_sub', sum_endpoint_reindex true, sum_endpoint_reindex false]
  all_goals
    intro p hp
    cases p with
    | nil => rfl
    | cons a p => cases p with
      | nil => rfl
      | cons d p => cases p with
        | nil => exact (hp rfl).elim
        | cons _ _ => rfl

end Boundary

/-- Retain precisely the other letters of the lower truncation. -/
def keepLayer (h : B → ℤ) (q : ℤ) (a : B) : Bool := decide (h a ≠ q)

/-- The genuine first nonzero error coefficient in the omitted layer. -/
noncomputable def layerCochain (h : B → ℤ) (q : ℤ) (F : Words k A →ₗ[k] Words k B)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B) (w : List A) : Letters k B :=
  select (fun a => !(keepLayer h q a)) (corestrict (defect F b b' (word w)))

theorem layerCochain_support (h : B → ℤ) (q : ℤ) (F : Words k A →ₗ[k] Words k B)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (w : List A) (a : B) (ha : a ∈ (layerCochain h q F b b' w).support) : h a = q := by
  by_contra ne
  have hz := Finsupp.mem_support_iff.mp ha
  apply hz
  simp [layerCochain,select,keepLayer,ne]

/-- The actual obstruction (not a postulated cocycle) is in the kernel
of the odd-degree suspended boundary. This works on *every* arity. -/
theorem obstruction_cocycle
    (h : B → ℤ) (q : ℤ) (bottom : ∀ a, q ≤ h a) (g : A → ℤ) (all : ∀ a, g a ≤ -1)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (one : ∀ w a, a ∈ ((corestrict.comp b') (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, (corestrict.comp b') (word [a]) = 0)
    (f : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (odd : Odd g b) (odd' : Odd h b') (b₀ : b 1 = 0) (b₀' : b' 1 = 0)
    (sq : b.comp b = 0) (sq' : b'.comp b' = 0)
    (lower : (diagonal (select (keepLayer h q))).toLinearMap.comp
      (defect (expand f) b b') = 0) :
    suspensionBoundary 1 (corestrict.comp b') h b f (layerCochain h q (expand f) b b') = 0 := by
  let F := expand f
  let G := F.comp (parity g)
  let c := layerCochain h q F b b'
  have mark : marked F G c = defect F b b' :=
    defect_marked_new_layer f g h grade odd odd' b₀ b₀' (keepLayer h q) lower
  have hI : F 1 = 1 := expand_empty f
  have hG : G 1 = 1 := by simp only [G,LinearMap.comp_apply,parity_one,hI]
  have Fc : Counital F := expand_preserves_counit f
  have Gc : Counital G := (parity_counital g).comp Fc
  have src := marked_corestrict hI hG Fc Gc c
  have top := layerCochain_support h q F b b'
  have ident := bianchi F b b' sq sq'
  rw [← mark] at ident
  funext w
  have e := congrArg (fun v => corestrict (v (word w))) ident
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,map_add,map_zero] at e
  have se := LinearMap.congr_fun src (b (word w))
  simp only [LinearMap.comp_apply] at se
  rw [se] at e
  have te := projected_marked_target h q bottom g all (corestrict.comp b') one unary f c grade top w
  simp only [LinearMap.comp_apply] at te
  rw [te] at e
  change suspensionBoundary 1 (corestrict.comp b') h b f c w = 0
  simpa [suspensionBoundary,koszulSign,sub_eq_add_neg,add_assoc] using e

/-- The source insertion in the main identity is not a separate
assumed expansion: uncurved odd coderivations are their own marked
insertion on the corestriction of the source operations. -/
theorem source_is_insertion (g : A → ℤ)
    {b : Words k A →ₗ[k] Words k A} (odd : Odd g b) (b₀ : b 1 = 0) :
    insertionBar g (fun w => corestrict (b (word w))) = b := by
  have ci : Coal (LinearMap.id : Words k A →ₗ[k] Words k A) := by
    simp only [Coal,LinearMap.comp_id,TensorProduct.map_id,LinearMap.id_comp]
  have ei : Counital (LinearMap.id : Words k A →ₗ[k] Words k A) := by
    simp only [Counital,LinearMap.comp_id]
  rw [insertion_eq_marked]
  exact relative_marked ci (parity_coal g) odd rfl (parity_one g) ei (parity_counital g) b₀


/-- Read the two endpoint actions in (m_2) coordinates. The sign
on the odd left flank cancels the Koszul sign from the degree −1
first suspended argument of (b'_2). The source term is *added*,
unlike the correction boundary. -/
theorem odd_boundary_endpoints
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ) (q : ℤ)
    (b : Words k A →ₗ[k] Words k A) (f c : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ i a, a ∈ (c i).support → h a = q)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (binary : ∀ a b : B, D (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    suspensionBoundary 1 D h b f c (a::r) =
      koszulSign k q • m₂ (c u) (degreeZero h (f [z])) +
        m₂ (degreeZero h (f [a])) (c r) + taylor c (b (word (a::r))) := by
  have eR := right_endpoint D h g f c all grade u z hu
  rw [← split] at eR
  unfold suspensionBoundary
  rw [eR,left_endpoint D h g f c all grade a r hr,
    signed_binary _ h m₂ binary, signed_binary _ h m₂ binary,
    parityLetter_grade h q _ (top u), parityLetter_grade h (-1) _
      (fun x hx => (degreeZero_support h (f [a]) hx).1),minus_one_sign]
  have one : koszulSign k 1 = -1 := by unfold koszulSign; rw [if_neg (by decide)]
  rw [one]
  simp only [map_smul,LinearMap.smul_apply,neg_one_smul,map_neg,LinearMap.neg_apply,
    sub_eq_add_neg,neg_neg]
end HigherReconstruction.BarBianchi

#print axioms HigherReconstruction.BarBianchi.bianchi
#print axioms HigherReconstruction.BarBianchi.signed_site
#print axioms HigherReconstruction.BarBianchi.zero_boundary_is_variation
#print axioms HigherReconstruction.BarBianchi.projected_marked_target
#print axioms HigherReconstruction.BarBianchi.layerCochain_support
#print axioms HigherReconstruction.BarBianchi.obstruction_cocycle
#print axioms HigherReconstruction.BarBianchi.source_is_insertion
#print axioms HigherReconstruction.BarBianchi.odd_boundary_endpoints


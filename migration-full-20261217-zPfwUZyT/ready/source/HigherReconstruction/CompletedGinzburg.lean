import HigherReconstruction.CompletedPaths
import HigherReconstruction.MoserProducts

/-!
# Projection of the Ginzburg differential

`geom:ginzburg`, lines 2755–63. Use the same noncommutative words,
cyclic cuts and completed series as in §7. For a surviving arrow, each
cut commutes with erasing words through a deleted vertex. For a removed
arrow this is false on unrestricted words, but both sides vanish for
closed paths of length at least two. We prove the latter separately,
including the endpoint argument. The two terms in the moment map are
also projected separately; loops contribute *both* terms.
-/

noncomputable section
namespace HigherReconstruction.CompletedGinzburg

open HigherReconstruction.Moser
open HigherReconstruction.CompletedQuotient

variable {X k : Type*} [Field k]

section Letters

variable (keep : X → Prop) [DecidablePred keep]

def Good (u : List X) : Prop := ∀ a ∈ u, keep a

instance (u : List X) : Decidable (Good keep u) := by
  unfold Good
  infer_instance

omit [DecidablePred keep] in
@[simp] theorem good_nil : Good keep [] := by simp [Good]

omit [DecidablePred keep] in
@[simp] theorem good_cons (x : X) (u : List X) :
    Good keep (x :: u) ↔ keep x ∧ Good keep u := by
  simp [Good]

omit [DecidablePred keep] in
@[simp] theorem good_append (u v : List X) :
    Good keep (u ++ v) ↔ Good keep u ∧ Good keep v := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨hu,hv⟩ a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)

/-- Projection retains a word exactly when all its letters survive. It
does not concatenate fragments after deleting a bad letter. -/
def eraseBad (k : Type*) [Field k] : Module.End k (Poly k X) :=
  Finsupp.linearCombination k (fun u => if Good keep u then word k u else 0)

@[simp] theorem erase_word (u : List X) :
    eraseBad keep k (word k u) = if Good keep u then word k u else 0 := by
  simp [eraseBad,word]

theorem erase_same (p : Poly k X) :
    eraseBad keep k (eraseBad keep k p) = eraseBad keep k p := by
  induction p using word_ind with
  | one u => by_cases h : Good keep u <;> simp [h]
  | zero => simp
  | add _ _ hp hq => simp only [map_add,hp,hq]
  | smul _ _ hp => simp only [map_smul,hp]

theorem erase_cat (p r : Poly k X) :
    eraseBad keep k (cat k X p r) = cat k X (eraseBad keep k p) (eraseBad keep k r) := by
  induction p using word_ind with
  | one u =>
    induction r using word_ind with
    | one v =>
      by_cases hu : Good keep u <;> by_cases hv : Good keep v <;> simp [hu,hv]
    | zero => simp
    | add _ _ hp hq => simp only [map_add,hp,hq]
    | smul _ _ hp => simp only [map_smul,hp]
  | zero => simp
  | add _ _ hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | smul _ _ hp => simp only [map_smul,LinearMap.smul_apply,hp]

theorem erase_comm : comm k X ≤ (comm k X).comap (eraseBad keep k) := by
  apply Submodule.span_le.mpr
  rintro p ⟨u,v,rfl⟩
  change eraseBad keep k (word k (u ++ v) - word k (v ++ u)) ∈ comm k X
  rw [map_sub, erase_word, erase_word]
  by_cases h : Good keep u ∧ Good keep v
  · rw [if_pos ((good_append keep u v).mpr h),
        if_pos ((good_append keep v u).mpr (And.symm h))]
    exact Submodule.subset_span ⟨u,v,rfl⟩
  · have h' : ¬Good keep (v ++ u) := fun he => h (And.symm ((good_append keep v u).mp he))
    rw [if_neg (mt (good_append keep u v).mp h),if_neg h',sub_zero]
    exact (comm k X).zero_mem

def eraseCyc (k : Type*) [Field k] : Module.End k (Cyc k X) :=
  (comm k X).mapQ (comm k X) (eraseBad keep k) (erase_comm keep)

theorem erase_trace (p : Poly k X) :
    eraseCyc keep k (trace k X p) = trace k X (eraseBad keep k p) := rfl

def eraseSeries (W : Series k X) : Series k X := fun n => eraseBad keep k (W n)

theorem erase_times (P Q : Series k X) :
    eraseSeries keep (times P Q) = times (eraseSeries keep P) (eraseSeries keep Q) := by
  funext n
  simp only [eraseSeries,times,map_sum,erase_cat]

theorem erase_graded {w : X → ℕ} {W : Series k X} (h : Graded w W) :
    Graded w (eraseSeries keep W) := by
  intro n
  change eraseBad keep k (W n) ∈ homogeneous k w n
  have hn := h n
  generalize W n = p at hn ⊢
  induction hn using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u,hu,rfl⟩ := hp
    rw [erase_word]
    split
    · exact word_mem _ _ hu
    · exact (homogeneous k w n).zero_mem
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact (homogeneous k w n).add_mem h₁ h₂
  | smul c _ _ h₁ =>
    rw [map_smul]
    exact (homogeneous k w n).smul_mem c h₁

variable [DecidableEq X]

/-- The cut produces the suffix followed by the prefix. If i survives,
all other letters are still present, in particular any deleted letter. -/
theorem erase_cuts {i : X} (hi : keep i) (u z : List X) :
    eraseBad keep k (cuts k i u z) = if Good keep (u ++ z) then cuts k i u z else 0 := by
  induction u generalizing z with
  | nil => simp [cuts]
  | cons x u ih =>
    rw [cuts,map_add,ih]
    by_cases he : i = x
    · subst x
      by_cases hu : Good keep u <;> by_cases hz : Good keep z <;> simp [hi,hu,hz]
    · by_cases hx : keep x <;> by_cases hu : Good keep u <;> by_cases hz : Good keep z <;>
        simp [he,hx,hu,hz]

theorem erase_deriv {i : X} (hi : keep i) (p : Poly k X) :
    eraseBad keep k (deriv k i p) = deriv k i (eraseBad keep k p) := by
  induction p using word_ind with
  | one u =>
    rw [deriv_word,erase_cuts keep hi,erase_word,List.append_nil]
    split <;> simp
  | zero => simp
  | add _ _ hp hq => simp only [map_add,hp,hq]
  | smul _ _ hp => simp only [map_smul,hp]

theorem erase_cyclicDeriv {i : X} (hi : keep i) (c : Cyc k X) :
    eraseBad keep k (cyclicDeriv k i c) = cyclicDeriv k i (eraseCyc keep k c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ p => exact erase_deriv keep hi p

theorem erase_dCyc (w : X → ℕ) {i : X} (hi : keep i) (W : Series k X) :
    eraseSeries keep (dCyc w i W) = dCyc w i (eraseSeries keep W) := by
  funext n
  exact erase_deriv keep hi (W (n+w i))

omit [DecidablePred keep] in
theorem cuts_empty {i : X} (hi : ¬keep i) {u : List X} (hu : Good keep u) (z : List X) :
    cuts k i u z = 0 := by
  induction u generalizing z with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨hx,hu'⟩ := (good_cons keep x u).mp hu
    have ne : i ≠ x := fun he => hi (he.symm ▸ hx)
    rw [cuts,if_neg ne,zero_add,ih hu']

theorem deriv_erase_zero {i : X} (hi : ¬keep i) (p : Poly k X) :
    deriv k i (eraseBad keep k p) = 0 := by
  induction p using word_ind with
  | one u =>
    rw [erase_word]
    split
    next h => rw [deriv_word,cuts_empty keep hi h]
    next => rw [map_zero]
  | zero => simp
  | add _ _ hp hq => simp only [map_add,hp,hq,add_zero]
  | smul _ _ hp => simp only [map_smul,hp,smul_zero]

theorem erased_cuts_zero (i : X) (u z : List X)
    (h : ∀ l r, u = l ++ i :: r → ¬Good keep (r ++ (z ++ l))) :
    eraseBad keep k (cuts k i u z) = 0 := by
  induction u generalizing z with
  | nil => simp [cuts]
  | cons x u ih =>
    have rem : ∀ l r, u = l ++ i :: r → ¬Good keep (r ++ (z ++ [x] ++ l)) := by
      intro l r he
      simpa [List.append_assoc] using h (x :: l) r (by simp [he])
    rw [cuts,map_add,ih _ rem,add_zero]
    by_cases hx : i = x
    · subst x
      have hbad : ¬Good keep (u ++ z) := by simpa using h [] u rfl
      rw [if_pos rfl,erase_word,if_neg hbad]
    · rw [if_neg hx,map_zero]

end Letters

section Paths

variable {A V : Type*} (q : GradedQuiver V A) (e : V)

def survives (a : A) : Prop := q.src a ≠ e ∧ q.dst a ≠ e

instance [DecidableEq V] : DecidablePred (survives q e) := by
  intro a
  unfold survives
  infer_instance

def finish : V → List A → V
  | v, [] => v
  | _, a :: w => finish (q.dst a) w

theorem finish_append (v : V) (u w : List A) :
    finish q v (u ++ w) = finish q (finish q v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih => exact ih (q.dst a)

theorem composable_append (v : V) (u w : List A) :
    q.Composable v (u ++ w) ↔ q.Composable v u ∧ q.Composable (finish q v u) w := by
  induction u generalizing v with
  | nil => simp [GradedQuiver.Composable,finish]
  | cons a u ih => simp [GradedQuiver.Composable,finish,ih,and_assoc]

/-- Closed paths are defined before cutting at any marked occurrence. -/
def Closed (u : List A) : Prop := ∃ v, q.Composable v u ∧ finish q v u = v

theorem cut_endpoints {l r : List A} {a : A} (h : Closed q (l ++ a :: r)) :
    q.Composable (q.dst a) (r ++ l) ∧ finish q (q.dst a) (r ++ l) = q.src a := by
  obtain ⟨v,hc,hf⟩ := h
  rw [composable_append] at hc
  rw [finish_append,finish] at hf
  obtain ⟨hl,ha,hr⟩ := hc
  rw [composable_append,finish_append,hf]
  exact ⟨⟨hr,hl⟩,ha.symm⟩

theorem safe_ends {v : V} {u : List A} (hc : q.Composable v u)
    (hne : u ≠ []) (h : Good (survives q e) u) : v ≠ e ∧ finish q v u ≠ e := by
  induction u generalizing v with
  | nil => exact (hne rfl).elim
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := (good_cons _ _ _).mp h
    obtain ⟨hs,hc'⟩ := hc
    refine ⟨hs ▸ ha.1,?_⟩
    cases u with
    | nil => exact ha.2
    | cons b u => exact (ih hc' (by simp) hu).2

theorem good_not_visit (p : q.Path) (hne : p.arrows ≠ []) :
    Good (survives q e) p.arrows ↔ ¬q.Visits e p := by
  constructor
  · intro h hp
    rcases hp with hp | ⟨a,ha,hend⟩
    · exact (safe_ends q e p.valid hne h).1 hp
    · exact (h a ha).2 hend
  · intro hp
    have hv : p.start ≠ e := fun he => hp (Or.inl he)
    have ht : ∀ a ∈ p.arrows, q.dst a ≠ e := fun a ha he => hp (Or.inr ⟨a,ha,he⟩)
    clear hp hne
    obtain ⟨v,u,hc⟩ := p
    change v ≠ e at hv
    change ∀ a ∈ u, q.dst a ≠ e at ht
    change Good _ u
    induction u generalizing v with
    | nil => simp
    | cons a u ih =>
      obtain ⟨hs,hc'⟩ := hc
      have ha := ht a (by simp)
      exact (good_cons _ _ _).mpr ⟨⟨hs.symm ▸ hv,ha⟩,
        ih (q.dst a) hc' ha (fun b hb => ht b (List.mem_cons_of_mem _ hb))⟩

/-- At a removed arrow, cyclicity matters: cutting an arbitrary open word
could delete its only bad letter. For a cycle of length ≥2, the nonempty
complementary path still touches one of the removed endpoints. -/
theorem cut_bad {a : A} (ha : ¬survives q e a) {l r : List A}
    (hc : Closed q (l ++ a :: r)) (hlen : 2 ≤ (l ++ a :: r).length) :
    ¬Good (survives q e) (r ++ l) := by
  intro h
  obtain ⟨hpath,hend⟩ := cut_endpoints q hc
  have ne : r ++ l ≠ [] := by
    intro he
    have hzero := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen hzero
    omega
  obtain ⟨hd,hs⟩ := safe_ends q e hpath ne h
  exact ha ⟨hend ▸ hs,hd⟩

/-- Degreewise span of nontrivial closed paths. We only need order ≥2
here, whereas the minimal Ginzburg model in §6 has order ≥3. -/
def cyclesAtLeastTwo (k : Type*) [Field k] : Submodule k (Poly k A) :=
  Submodule.span k {p | ∃ u, Closed q u ∧ 2 ≤ u.length ∧ p = word k u}

variable [DecidableEq V] [DecidableEq A]

theorem removed_deriv {a : A} (ha : ¬survives q e a)
    {p : Poly k A} (hp : p ∈ cyclesAtLeastTwo q k) :
    eraseBad (survives q e) k (deriv k a p) = 0 := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u,hc,hlen,rfl⟩ := h
    rw [deriv_word]
    apply erased_cuts_zero
    intro l r hu
    subst u
    exact cut_bad q e ha hc hlen
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [map_smul,map_smul,hx,smul_zero]

theorem removed_dCyc (w : A → ℕ) {a : A} (ha : ¬survives q e a)
    {W : Series k A} (hW : ∀ n, W n ∈ cyclesAtLeastTwo q k) :
    eraseSeries (survives q e) (dCyc w a W) = 0 ∧
    dCyc w a (eraseSeries (survives q e) W) = 0 := by
  constructor
  · funext n
    exact removed_deriv q e ha (hW (n+w a))
  · funext n
    exact deriv_erase_zero _ ha (W (n+w a))

/-- The surviving assertion works on any series. With the genuine cycle
and length hypotheses it also holds for removed arrows, both sides zero. -/
theorem project_potential (w : A → ℕ) (a : A)
    {W : Series k A} (hW : ∀ n, W n ∈ cyclesAtLeastTwo q k) :
    eraseSeries (survives q e) (dCyc w a W) =
      dCyc w a (eraseSeries (survives q e) W) := by
  by_cases ha : survives q e a
  · exact erase_dCyc _ w ha W
  · obtain ⟨h₁,h₂⟩ := removed_dCyc q e w ha hW
    exact h₁.trans h₂.symm

end Paths

section Moment

variable {A V : Type*} (q : GradedQuiver V A) (e : V) [DecidableEq V]

/-- Original and opposite arrows with their actual source and target. -/
def doubled : GradedQuiver V (A ⊕ A) where
  src := Sum.elim q.src q.dst
  dst := Sum.elim q.dst q.src
  deg := Sum.elim (fun _ => 0) (fun _ => 1)

omit [DecidableEq V] in
@[simp] theorem keep_arrow (a : A) :
    survives (doubled q) e (.inl a) ↔ survives q e a := Iff.rfl

omit [DecidableEq V] in
@[simp] theorem keep_opposite (a : A) :
    survives (doubled q) e (.inr a) ↔ survives q e a :=
  and_comm

/-- The vertex-i part of aa* − a*a. Both terms occur for a loop. -/
def momentTerm (k : Type*) [Field k] (i : V) (a : A) : Poly k (A ⊕ A) :=
  (if q.src a = i then word k [.inl a,.inr a] else 0) -
  (if q.dst a = i then word k [.inr a,.inl a] else 0)

def moment (k : Type*) [Field k] (i : V) (arrows : Finset A) : Poly k (A ⊕ A) :=
  ∑ a ∈ arrows, momentTerm q k i a

theorem moment_term_projection (i : V) (a : A) :
    eraseBad (survives (doubled q) e) k (momentTerm q k i a) =
      if survives q e a then momentTerm q k i a else 0 := by
  by_cases hs : q.src a = i <;> by_cases ht : q.dst a = i <;>
    by_cases h : survives q e a <;> simp [momentTerm, hs, ht, h]

/-- Precisely the surviving commutators, without imposing a loop-free
hypothesis or dropping negative terms. -/
theorem moment_projection (i : V) (arrows : Finset A) :
    eraseBad (survives (doubled q) e) k (moment q k i arrows) =
      moment q k i (arrows.filter (survives q e)) := by
  rw [moment,map_sum,moment,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun a _ => moment_term_projection q e i a)

theorem moment_removed (arrows : Finset A) :
    eraseBad (survives (doubled q) e) k (moment q k e arrows) = 0 := by
  rw [moment_projection, moment]
  apply Finset.sum_eq_zero
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  simp [momentTerm,h.1,h.2]

end Moment

/-- Negative control: dropping the closed-path hypothesis for a removed
arrow is unsound. For an open word ab cutting the only deleted letter
leaves b, whereas first projecting the word gives zero. -/
theorem open_word_warning (k : Type*) [Field k] (keep : X → Prop) [DecidablePred keep]
    [DecidableEq X] {a b : X} (ha : ¬keep a) (hb : keep b) :
    eraseBad keep k (deriv k a (word k [a,b])) ≠
      deriv k a (eraseBad keep k (word k [a,b])) := by
  have ne : a ≠ b := fun h => ha (h.symm ▸ hb)
  intro he
  have hw : word k [b] = (0 : Poly k X) := by simpa [cuts,ne,ha,hb] using he
  have h := DFunLike.congr_fun hw [b]
  simp [word] at h

#print axioms erase_times
#print axioms erase_cyclicDeriv
#print axioms erase_dCyc
#print axioms good_not_visit
#print axioms cut_endpoints
#print axioms removed_dCyc
#print axioms project_potential
#print axioms moment_projection
#print axioms moment_removed
#print axioms open_word_warning

end HigherReconstruction.CompletedGinzburg

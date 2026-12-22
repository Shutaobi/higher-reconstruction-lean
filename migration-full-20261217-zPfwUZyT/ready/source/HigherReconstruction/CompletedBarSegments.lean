import HigherReconstruction.CompletedPathProduct

/-!
# Actual h-word segmentation and the completed bar topology

§6.1, 2525–2543, and §6.3, 2650–2655. A composable expanded word
splits at each h into one head and q tail segments, where adjacent
segments meet at e. Empty segments are allowed. The inverse
segmentation constructs the expanded quiver basis without assuming
it is merely a formal list of bar symbols.
-/

namespace HigherReconstruction.CompletedBarSegments

universe u v w

open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (withH weight origWeight hWeight wordDegree)

variable {V : Type v} {A : Type w} (q : GradedQuiver V A) (e : V)

structure Segments (A : Type w) where
  head : List A
  tail : List (List A)
deriving DecidableEq

def stitchTail : List (List A) → List (A ⊕ Unit)
  | [] => []
  | s :: t => .inr () :: (s.map Sum.inl ++ stitchTail t)

def stitch (s : Segments A) : List (A ⊕ Unit) := s.head.map Sum.inl ++ stitchTail s.tail

def segment : List (A ⊕ Unit) → Segments A
  | [] => ⟨[],[]⟩
  | .inl a :: t => ⟨a :: (segment t).head, (segment t).tail⟩
  | .inr _ :: t => ⟨[],(segment t).head :: (segment t).tail⟩

@[simp] theorem stitch_segment (s : List (A ⊕ Unit)) : stitch (segment s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | inl a => exact congrArg (Sum.inl a :: ·) ih
    | inr h => cases h; exact congrArg (Sum.inr () :: ·) ih

theorem segment_map_append (l : List A) (w : List (A ⊕ Unit)) :
    segment (l.map Sum.inl ++ w) = ⟨l ++ (segment w).head,(segment w).tail⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.cons_append,segment,ih]

theorem segment_stitch (s : Segments A) : segment (stitch s) = s := by
  obtain ⟨h,t⟩ := s
  induction t generalizing h with
  | nil => simpa [segment,stitch,stitchTail] using segment_map_append h []
  | cons s t ih =>
    change segment (h.map Sum.inl ++ Sum.inr () :: (s.map Sum.inl ++ stitchTail t)) =
      ⟨h,s::t⟩
    rw [segment_map_append,segment]
    change Segments.mk (h ++ []) ((segment (stitch ⟨s,t⟩)).head ::
      (segment (stitch ⟨s,t⟩)).tail) = _
    rw [ih,List.append_nil]

def segEquiv : List (A ⊕ Unit) ≃ Segments A where
  toFun := segment
  invFun := stitch
  left_inv := stitch_segment
  right_inv := segment_stitch

/-- The first segment starts at v; at each separator the previous end
and next start have to be e. This gives De ⊗ (eDe)^{q−1} ⊗ eD for q>0. -/
def BarComposable : V → List A → List (List A) → Prop
  | v, h, [] => q.Composable v h
  | v, h, l :: ls => q.Composable v h ∧ finish q v h = e ∧ BarComposable e l ls

@[simp] theorem finish_original (v : V) (s : List A) :
    finish (withH q e) v (s.map Sum.inl) = finish q v s := by
  induction s generalizing v with
  | nil => rfl
  | cons a s ih => exact ih (q.dst a)

@[simp] theorem comp_original (v : V) (s : List A) :
    (withH q e).Composable v (s.map Sum.inl) ↔ q.Composable v s := by
  induction s generalizing v with
  | nil => rfl
  | cons a s ih =>
    change (q.src a = v ∧ (withH q e).Composable (q.dst a) (s.map Sum.inl)) ↔
      (q.src a = v ∧ q.Composable (q.dst a) s)
    rw [ih]

theorem composable_stitch (v : V) (s : Segments A) :
    (withH q e).Composable v (stitch s) ↔ BarComposable q e v s.head s.tail := by
  obtain ⟨h,t⟩ := s
  induction t generalizing v h with
  | nil => simp [stitch,stitchTail,BarComposable]
  | cons a t ih =>
    change (withH q e).Composable v (h.map Sum.inl ++ Sum.inr () :: stitch ⟨a,t⟩)
      ↔ q.Composable v h ∧ finish q v h = e ∧ BarComposable q e e a t
    rw [composable_append,comp_original,finish_original]
    have p : (withH q e).Composable (finish q v h) (Sum.inr () :: stitch ⟨a,t⟩) ↔
        finish q v h = e ∧ (withH q e).Composable e (stitch ⟨a,t⟩) := by
      change (e = finish q v h ∧ _) ↔ (finish q v h = e ∧ _)
      rw [eq_comm (a:=e)]
      rfl
    rw [p,ih]

structure BarPath where
  start : V
  pieces : Segments A
  legal : BarComposable q e start pieces.head pieces.tail

def toPath (b : BarPath q e) : (withH q e).Path :=
  ⟨b.start, stitch b.pieces, (composable_stitch q e b.start b.pieces).mpr b.legal⟩

def fromPath (p : (withH q e).Path) : BarPath q e :=
  ⟨p.start, segment p.arrows, (composable_stitch q e p.start (segment p.arrows)).mp
    (by simpa only [stitch_segment] using p.valid)⟩

theorem to_from (p : (withH q e).Path) : toPath q e (fromPath q e p) = p := by
  cases p
  simp only [fromPath,toPath,stitch_segment]

theorem from_to (p : BarPath q e) : fromPath q e (toPath q e p) = p := by
  cases p
  simp only [fromPath,toPath,segment_stitch]

def pathEquiv : BarPath q e ≃ (withH q e).Path :=
  ⟨toPath q e,fromPath q e,from_to q e,to_from q e⟩


/-- Concatenation merges the last segment on the left and the first
segment on the right; it never inserts a new h. -/
def merge : List A → List (List A) → Segments A → Segments A
  | l,[],r => ⟨l ++ r.head,r.tail⟩
  | l,h::t,r => ⟨l,(merge h t r).head :: (merge h t r).tail⟩

theorem stitch_merge (l : List A) (t : List (List A)) (r : Segments A) :
    stitch (merge l t r) = stitch ⟨l,t⟩ ++ stitch r := by
  induction t generalizing l with
  | nil => simp [merge,stitch,stitchTail,List.append_assoc]
  | cons a t ih =>
    change l.map Sum.inl ++ (Sum.inr () :: stitch (merge a t r)) =
      (l.map Sum.inl ++ (Sum.inr () :: stitch ⟨a,t⟩)) ++ stitch r
    rw [ih,List.append_assoc]
    rfl

def endVertex (p : BarPath q e) : V := finish (withH q e) p.start (stitch p.pieces)

theorem comp_merge (p r : BarPath q e) (he : endVertex q e p = r.start) :
    BarComposable q e p.start (merge p.pieces.head p.pieces.tail r.pieces).head
      (merge p.pieces.head p.pieces.tail r.pieces).tail := by
  rw [← composable_stitch q e p.start (merge p.pieces.head p.pieces.tail r.pieces),
    stitch_merge,composable_append]
  refine ⟨(toPath q e p).valid,?_⟩
  change (withH q e).Composable (endVertex q e p) (stitch r.pieces)
  rw [he]
  exact (toPath q e r).valid

def concat (p r : BarPath q e) (he : endVertex q e p = r.start) : BarPath q e :=
  ⟨p.start, merge p.pieces.head p.pieces.tail r.pieces, comp_merge q e p r he⟩

theorem concat_arrows (p r : BarPath q e) (he : endVertex q e p = r.start) :
    (toPath q e (concat q e p r he)).arrows =
      (toPath q e p).arrows ++ (toPath q e r).arrows := stitch_merge _ _ _

def segmentLengths (s : Segments A) : List ℕ := s.head.length :: s.tail.map List.length

@[simp] theorem orig_map (l : List A) : weight origWeight (l.map Sum.inl) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 1 + weight origWeight (l.map Sum.inl) = l.length+1
    omega

@[simp] theorem h_map (l : List A) : weight hWeight (l.map Sum.inl) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 0 + weight hWeight (l.map Sum.inl) = 0
    omega

theorem orig_tail (t : List (List A)) :
    weight origWeight (stitchTail t) = (t.map List.length).sum := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    change 0 + weight origWeight (l.map Sum.inl ++ stitchTail t) =
      l.length + (t.map List.length).sum
    rw [CompletedPathProduct.weight_append,orig_map,ih,Nat.zero_add]

theorem h_tail (t : List (List A)) :
    weight hWeight (stitchTail t) = t.length := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    change 1 + weight hWeight (l.map Sum.inl ++ stitchTail t) = t.length+1
    rw [CompletedPathProduct.weight_append,h_map,ih,Nat.zero_add,Nat.add_comm]

theorem orig_stitch (s : Segments A) :
    weight origWeight (stitch s) = (segmentLengths s).sum := by
  rw [stitch,CompletedPathProduct.weight_append,orig_map,orig_tail,segmentLengths,List.sum_cons]

theorem h_stitch (s : Segments A) :
    weight hWeight (stitch s) = s.tail.length := by
  rw [stitch,CompletedPathProduct.weight_append,h_map,h_tail,Nat.zero_add]

/-- Exact rectangular vs total indexing bounds in degree −d. -/
theorem cofinal_segments (d : ℕ) (s : Segments A) (m : ℕ)
    (hd : wordDegree (withH q e) (stitch s) = d) :
    (weight origWeight (stitch s) ≤ m → ∀ n ∈ segmentLengths s, n ≤ m) ∧
    ((∀ n ∈ segmentLengths s, n ≤ m) → weight origWeight (stitch s) ≤ (d+1)*m) := by
  have h := CompletedPathProduct.h_count_le q e (stitch s)
  rw [h_stitch,hd] at h
  rw [orig_stitch]
  exact segment_bounds (segmentLengths s) d m (by simp [segmentLengths]; omega)

section Coordinates

variable {R : Type u} [CommRing R]

/-- The coordinate transport is linear over the coefficient ring. -/
def coeffEquiv : (BarPath q e → R) ≃ₗ[R] ((withH q e).Path → R) where
  toFun x p := x (fromPath q e p)
  invFun x p := x (toPath q e p)
  left_inv x := by funext p; exact congrArg x (from_to q e p)
  right_inv x := by funext p; exact congrArg x (to_from q e p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def degree (p : BarPath q e) : ℕ := wordDegree (withH q e) (stitch p.pieces)
def width (p : BarPath q e) : ℕ := weight origWeight (stitch p.pieces)

def Rect (n : ℕ) (p : BarPath q e) : Prop := ∀ m ∈ segmentLengths p.pieces, m ≤ n

instance (n : ℕ) (p : BarPath q e) : Decidable (Rect q e n p) := by
  unfold Rect
  infer_instance

theorem rect_mono {n m : ℕ} (he : n ≤ m) {p : BarPath q e}
    (h : Rect q e n p) : Rect q e m p :=
  fun l hl => le_trans (h l hl) he

theorem rect_of_total {n : ℕ} {p : BarPath q e} (h : width q e p ≤ n) :
    Rect q e n p := (cofinal_segments q e (degree q e p) p.pieces n rfl).1 h

theorem total_of_rect {n : ℕ} {p : BarPath q e} (h : Rect q e n p) :
    width q e p ≤ (degree q e p+1)*n :=
  (cofinal_segments q e (degree q e p) p.pieces n rfl).2 h

def barOn (d : ℕ) (x : BarPath q e → R) : Prop := ∀ p, degree q e p ≠ d → x p = 0

def AgreeRect (n : ℕ) (x y : BarPath q e → R) : Prop :=
  ∀ p, Rect q e n p → x p = y p

def AgreeTotal (n : ℕ) (x y : BarPath q e → R) : Prop :=
  ∀ p, width q e p ≤ n → x p = y p

/-- These are explicit uniform cofinality maps of coefficient jets
in a fixed degree, not just inequalities for one basis word. -/
theorem cofinal_jets {d n : ℕ} {x y : BarPath q e → R}
    (hx : barOn q e d x) (hy : barOn q e d y) :
    (AgreeRect q e n x y → AgreeTotal q e n x y) ∧
    (AgreeTotal q e ((d+1)*n) x y → AgreeRect q e n x y) := by
  constructor
  · intro h p hp
    exact h p (rect_of_total q e hp)
  · intro h p hp
    by_cases he : degree q e p = d
    · exact h p (by simpa only [he] using total_of_rect q e hp)
    · exact (hx p he).trans (hy p he).symm

def rectTrunc (n : ℕ) (x : BarPath q e → R) : BarPath q e → R :=
  fun p => if Rect q e n p then x p else 0

theorem rectTrunc_comp {n m : ℕ} (h : n ≤ m) (x : BarPath q e → R) :
    rectTrunc q e n (rectTrunc q e m x) = rectTrunc q e n x := by
  funext p
  by_cases he : Rect q e n p
  · simp [rectTrunc,he,rect_mono q e h he]
  · simp [rectTrunc,he]

structure RectJets where
  jet : ℕ → BarPath q e → R
  compatible : ∀ {n m}, n ≤ m → rectTrunc q e n (jet m) = jet n

namespace RectJets

variable (j : RectJets (R:=R) q e)

def limit : BarPath q e → R := fun p => j.jet (width q e p) p

theorem limit_eq {n : ℕ} {p : BarPath q e} (h : Rect q e n p) :
    j.limit q e p = j.jet n p := by
  have p₀ := rect_of_total q e (p:=p) (le_refl (width q e p))
  let m := max n (width q e p)
  have h₁ := congrFun (j.compatible (le_max_left n (width q e p))) p
  have h₂ := congrFun (j.compatible (le_max_right n (width q e p))) p
  change rectTrunc q e n (j.jet m) p = _ at h₁
  change rectTrunc q e (width q e p) (j.jet m) p = _ at h₂
  rw [rectTrunc,if_pos h] at h₁
  rw [rectTrunc,if_pos p₀] at h₂
  exact h₂.symm.trans h₁

theorem trunc_limit (n : ℕ) : rectTrunc q e n (j.limit q e) = j.jet n := by
  funext p
  by_cases h : Rect q e n p
  · exact (if_pos h).trans (j.limit_eq q e h)
  · have hh := congrFun (j.compatible (le_refl n)) p
    simpa [rectTrunc,h] using hh

theorem limit_degree {d : ℕ} (h : ∀ n, barOn q e d (j.jet n)) : barOn q e d (j.limit q e) :=
  fun p hp => h _ p hp

theorem unique {x : BarPath q e → R} (h : ∀ n, rectTrunc q e n x = j.jet n) :
     x = j.limit q e := by
  funext p
  have hp := congrFun (h (width q e p)) p
  simpa [rectTrunc,limit,rect_of_total q e (p:=p) (le_refl (width q e p))] using hp

end RectJets

/-- The compatible rectangular jets give a unique series in the actual
expanded path coefficients. -/
theorem rectangular_completion {d : ℕ} (j : RectJets (R:=R) q e)
    (hd : ∀ n, barOn q e d (j.jet n)) :
    ∃! x : (withH q e).Path → R,
      barOn q e d ((coeffEquiv q e).symm x) ∧
        ∀ n, rectTrunc q e n ((coeffEquiv q e).symm x) = j.jet n := by
  refine ⟨coeffEquiv q e (j.limit q e), ?_,?_⟩
  · simp only [LinearEquiv.symm_apply_apply]
    exact ⟨j.limit_degree q e hd,j.trunc_limit q e⟩
  · intro x hx
    have h := j.unique q e hx.2
    exact ((coeffEquiv q e).apply_symm_apply x).symm.trans (congrArg (coeffEquiv q e) h)

end Coordinates

#print axioms segEquiv
#print axioms composable_stitch
#print axioms pathEquiv
#print axioms comp_merge
#print axioms concat_arrows
#print axioms cofinal_segments
#print axioms coeffEquiv
#print axioms cofinal_jets
#print axioms rectangular_completion

end HigherReconstruction.CompletedBarSegments

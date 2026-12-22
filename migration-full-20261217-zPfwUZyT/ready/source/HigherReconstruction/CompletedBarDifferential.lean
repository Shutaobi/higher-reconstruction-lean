import HigherReconstruction.CompletedBarSegments

/-!
# The actual incoming d₀ coefficient in the completed h-path algebra

§6.3, 2657–2672. For each output path there are only finitely many
potential incoming insertions of h, at its cuts through e. The exact
signed contribution of one maximal block is derived below. The
complement of the block consists of the strict later cuts; it is not
silently omitted.
-/

namespace HigherReconstruction.CompletedBarDifferential

universe u v w

open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct

variable {V : Type v} {A : Type w} (q : GradedQuiver V A) (e : V)
variable {R : Type u} [CommRing R]

abbrev H := A ⊕ Unit
abbrev h : A ⊕ Unit := .inr ()

abbrev X (R : Type u) (V : Type v) (A : Type w) := Arr R V (A ⊕ Unit)

/-- Sum over all proper initial cuts (the right factor is nonempty). -/
def beforeCuts {α : Type*} {S : Type*} [AddMonoid S] (f : List α → List α → S) :
    List α → S
  | [] => 0
  | a :: s => f [] (a :: s) + beforeCuts (fun l r => f (a::l) r) s

theorem cuts_join {α : Type*} {S : Type*} [AddMonoid S]
    (f : List α → List α → S) (p s : List α) :
    sumCuts f (p ++ s) = beforeCuts (fun l r => f l (r ++ s)) p +
      sumCuts (fun l r => f (p ++ l) r) s := by
  induction p generalizing f with
  | nil => simp [beforeCuts]
  | cons a p ih => simp only [List.cons_append,sumCuts,beforeCuts,ih,add_assoc]

theorem before_zero {α : Type*} {S : Type*} [AddMonoid S]
    (f : List α → List α → S) (p : List α)
    (hf : ∀ l r, l ++ r = p → r ≠ [] → f l r = 0) :
    beforeCuts f p = 0 := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    rw [beforeCuts,hf [] _ rfl (by simp),zero_add]
    exact ih _ fun l r he hr => hf (a::l) r (by simp [he]) hr

theorem sign_zero (n : ℕ) : signAct n (0:R) = 0 := by simp [signAct]
theorem sign_add_val (n : ℕ) (x y : R) :
    signAct n (x+y) = signAct n x + signAct n y := by
  by_cases h : n % 2 = 0 <;> simp [signAct,h]; ac_rfl
theorem sign_mul_val (n : ℕ) (c x : R) : signAct n (c*x) = c * signAct n x := by
  by_cases h : n % 2 = 0 <;> simp [signAct,h]
theorem sign_neg (n : ℕ) (x : R) : signAct n (-x) = -signAct n x := by
  by_cases h : n % 2 = 0 <;> simp [signAct,h]
theorem sign_split (n m : ℕ) (x : R) :
    signAct (n+m) x = signAct n (signAct m x) := by
  by_cases h₁ : n % 2 = 0 <;> by_cases h₂ : m % 2 = 0
  · have hh : (n+m) % 2 = 0 := by omega
    simp [signAct,h₁,h₂,hh]
  · have hh : (n+m) % 2 ≠ 0 := by omega
    simp [signAct,h₁,h₂,hh]
  · have hh : (n+m) % 2 ≠ 0 := by omega
    simp [signAct,h₁,h₂,hh]
  · have hh : (n+m) % 2 = 0 := by omega
    simp [signAct,h₁,h₂,hh]

theorem cuts_sign {α : Type*} (n : ℕ) (f : List α → List α → R) (s : List α) :
    sumCuts (fun l r => signAct n (f l r)) s = signAct n (sumCuts f s) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih => rw [sumCuts,sumCuts,ih,sign_add_val]

variable [DecidableEq V]

/-- A single term of d₀ at an output cut. Note the sign uses the
negative degree of the entire prefix, including any earlier h. -/
def atCut (x : X R V A) (v : V) (l r : List (A ⊕ Unit)) : R :=
  if finish (withH q e) v l = e then
    signAct (wordDegree (withH q e) l) (x v (l ++ h :: r))
  else 0

def incoming (x : X R V A) (v : V) (s : List (A ⊕ Unit)) : R :=
  sumCuts (atCut q e x v) s

def preCoeff (x : X R V A) (v : V) (p : List (A ⊕ Unit)) : X R V A :=
  fun _ s => x v (p ++ s)

theorem cut_prefix (x : X R V A) (v : V) (p l r : List (A ⊕ Unit)) :
    atCut q e x v (p ++ l) r =
      signAct (wordDegree (withH q e) p)
        (atCut q e (preCoeff x v p) (finish (withH q e) v p) l r) := by
  simp only [atCut,finish_append,degree_append]
  split
  · rw [sign_split,List.append_assoc]
    rfl
  · exact (sign_zero _).symm

/-- Exact product of the sign of the prefix and the signed suffix
insertions, plus the insertions strictly before that prefix ends. -/
theorem incoming_append (x : X R V A) (v : V) (p s : List (A ⊕ Unit)) :
    incoming q e x v (p++s) =
      beforeCuts (fun l r => atCut q e x v l (r++s)) p +
      signAct (wordDegree (withH q e) p)
        (incoming q e (preCoeff x v p) (finish (withH q e) v p) s) := by
  rw [incoming,cuts_join,incoming,← cuts_sign]
  congr 1
  apply sumCuts_congr
  intro l r _
  exact cut_prefix q e x v p l r

/-- If the prefix ends at the first visit, strictly earlier terms
vanish and only the suffix formula remains. -/
theorem incoming_first_visit (x : X R V A) (v : V) (p s : List (A ⊕ Unit))
    (h₁ : finish (withH q e) v p = e)
    (h₂ : ∀ l r, l ++ r = p → r ≠ [] → finish (withH q e) v l ≠ e) :
    incoming q e x v (p++s) =
      signAct (wordDegree (withH q e) p) (incoming q e (preCoeff x v p) e s) := by
  rw [incoming_append,h₁,before_zero,zero_add]
  intro l r hl hr
  exact if_neg (h₂ l r hl hr)

theorem atCut_add (x y : X R V A) (v : V) (l r : List (A ⊕ Unit)) :
    atCut q e (x+y) v l r = atCut q e x v l r + atCut q e y v l r := by
  by_cases h : finish (withH q e) v l = e
  · simp only [atCut,h,if_true,Pi.add_apply,sign_add_val]
  · simp [atCut,h]

theorem atCut_smul (c : R) (x : X R V A) (v : V) (l r : List (A ⊕ Unit)) :
    atCut q e (c • x) v l r = c * atCut q e x v l r := by
  by_cases h : finish (withH q e) v l = e
  · simp only [atCut,h,if_true,Pi.smul_apply,smul_eq_mul,sign_mul_val]
  · simp [atCut,h]

/-- Actual degree +1 linear operator d₀ on the array space. -/
def D₀ : Module.End R (X R V A) where
  toFun x := incoming q e x
  map_add' x y := by
    funext v s
    change incoming q e (x+y) v s = incoming q e x v s + incoming q e y v s
    rw [incoming,incoming,incoming,← sumCuts_add]
    exact sumCuts_congr s fun l r _ => atCut_add q e x y v l r
  map_smul' c x := by
    funext v s
    change incoming q e (c • x) v s = c * incoming q e x v s
    rw [incoming,incoming,← sumCuts_mul_left]
    exact sumCuts_congr s fun l r _ => atCut_smul q e c x v l r


omit [DecidableEq V] in
theorem insert_composable (v : V) (l r : List (A ⊕ Unit))
    (hₑ : finish (withH q e) v l = e) :
    (withH q e).Composable v (l ++ h :: r) ↔
      (withH q e).Composable v (l ++ r) := by
  rw [composable_append,composable_append,hₑ]
  change ((withH q e).Composable v l ∧ e = e ∧ (withH q e).Composable e r) ↔
    ((withH q e).Composable v l ∧ (withH q e).Composable e r)
  simp

theorem incoming_valid {x : X R V A} (hx : x ∈ coeffs (withH q e) R) :
    D₀ q e x ∈ coeffs (withH q e) R := by
  intro v s hs
  change sumCuts (atCut q e x v) s = 0
  apply (sumCuts_congr (g:=fun _ _ => 0) s ?_).trans (sumCuts_zero s)
  intro l r hl
  by_cases hₑ : finish (withH q e) v l = e
  · rw [atCut,if_pos hₑ,hx v _ (fun h => hs (hl ▸ (insert_composable q e v l r hₑ).mp h)),
      sign_zero]
  · exact if_neg hₑ

omit [DecidableEq V] in
theorem deg_insert (l r : List (A ⊕ Unit)) :
    wordDegree (withH q e) (l ++ h :: r) =
      wordDegree (withH q e) (l ++ r) + 1 := by
  rw [degree_append,degree_append]
  change wordDegree (withH q e) l + (1 + wordDegree (withH q e) r) =
    wordDegree (withH q e) l + wordDegree (withH q e) r + 1
  omega

theorem orig_insert (l r : List (A ⊕ Unit)) :
    weight origWeight (l ++ h :: r) = weight origWeight (l ++ r) := by
  rw [weight_append,weight_append]
  change weight origWeight l + (0 + weight origWeight r) = _
  simp

theorem incoming_congr (x y : X R V A) (v : V) (s : List (A ⊕ Unit))
    (h : ∀ l r, l ++ r = s → x v (l ++ h :: r) = y v (l ++ h :: r)) :
    D₀ q e x v s = D₀ q e y v s := by
  apply sumCuts_congr
  intro l r hl
  simp [atCut,h l r hl]

theorem incoming_continuous (n : ℕ) {x y : X R V A} (h : SameBelow origWeight n x y) :
    SameBelow origWeight n (D₀ q e x) (D₀ q e y) := by
  intro v s hs
  apply incoming_congr
  intro l r hl
  apply h
  rw [orig_insert,hl]
  exact hs

theorem incoming_homogeneous (n : ℕ) {x : X R V A} (h : Homogeneous (withH q e) (n+1) x) :
    Homogeneous (withH q e) n (D₀ q e x) := by
  intro v s hs
  have hz : D₀ q e x v s = D₀ q e 0 v s := by
    apply incoming_congr
    intro l r hl
    have he : wordDegree (withH q e) (l ++ CompletedBarDifferential.h :: r) ≠ n+1 := by
      rw [deg_insert,hl]
      omega
    exact h _ _ he
  rw [hz,map_zero]
  rfl

theorem incoming_ground {x : X R V A} (h : Homogeneous (withH q e) 0 x) :
    D₀ q e x = 0 := by
  rw [← map_zero (D₀ q e)]
  funext v s
  apply incoming_congr
  intro l r _
  apply h
  rw [deg_insert]
  omega

theorem incoming_project (x : X R V A) :
    mask (withH q e) e (D₀ q e x) = 0 := by
  funext v s
  by_cases hv : Avoid (withH q e) e v s
  · rw [mask,if_pos hv]
    change sumCuts (atCut q e x v) s = 0
    apply (sumCuts_congr (g:=fun _ _ => 0) s ?_).trans (sumCuts_zero s)
    intro l r hl
    have h' := (avoid_append (withH q e) e v l r).mp (hl.symm ▸ hv)
    exact if_neg (finish_avoids _ _ h'.1)
  · exact if_neg hv

/-- The length-one augmentation really lands in the empty path of e. -/
theorem incoming_empty (x : X R V A) (v : V) :
    D₀ q e x v [] = if v = e then x v [h] else 0 := rfl


def block (A : Type*) : ℕ → List (A ⊕ Unit)
  | 0 => []
  | n+1 => h :: block A n

omit [CommRing R] [DecidableEq V] in
theorem pre_pre (x : X R V A) (v w : V) (p s : List (A ⊕ Unit)) :
    preCoeff (preCoeff x v p) w s = preCoeff x v (p ++ s) := by
  funext v' l
  exact congrArg (x v) (List.append_assoc p s l).symm

theorem incoming_pre_nil (x : X R V A) (v : V) (s : List (A ⊕ Unit)) :
    incoming q e (preCoeff x v []) v s = incoming q e x v s := by
  apply sumCuts_congr
  intro _ _ _
  rfl

theorem incoming_h_cons (x : X R V A) (s : List (A ⊕ Unit)) :
    incoming q e x e (h :: s) =
      x e (h :: h :: s) - incoming q e (preCoeff x e [h]) e s := by
  have he := incoming_append q e x e [h] s
  change incoming q e x e (h::s) =
    (atCut q e x e [] (h::s) + 0) + signAct 1 (incoming q e (preCoeff x e [h]) e s) at he
  simpa [atCut,finish,wordDegree,signAct,sub_eq_add_neg] using he

theorem sign_succ (n : ℕ) (x : R) : signAct (n+1) x = -signAct n x := by
  rw [Nat.add_comm,sign_split]
  rfl

/-- Count the m cuts internal to a block of m output h's, keeping the
boundary cut for the suffix. Even at an empty suffix, this boundary
cut must be counted. -/
theorem incoming_block_raw (x : X R V A) (m : ℕ) (s : List (A ⊕ Unit)) :
    incoming q e x e (block A m ++ s) =
      alternating (x e (block A (m+1) ++ s)) m +
      signAct m (incoming q e (preCoeff x e (block A m)) e s) := by
  induction m generalizing x with
  | zero =>
    change incoming q e x e s = 0 + incoming q e (preCoeff x e []) e s
    rw [zero_add,incoming_pre_nil]
  | succ m ih =>
    change incoming q e x e (h :: (block A m ++ s)) =
      (x e (h :: h :: (block A m ++ s)) -
        alternating (x e (h :: h :: (block A m ++ s))) m) +
        signAct (m+1) (incoming q e (preCoeff x e (h :: block A m)) e s)
    rw [incoming_h_cons,ih,pre_pre,sign_succ]
    abel

/-- The remaining cuts of the suffix after its first cut at e. -/
def laterCuts (x : X R V A) (s : List (A ⊕ Unit)) : R :=
  incoming q e x e s - x e (h::s)

/-- Signed incoming version of the paper's parity rule. Summing the
first m+1 possible h positions yields one term for even m; later
visits retain the (-1)^m sign. No finite-support premise occurs. -/
theorem incoming_block (x : X R V A) (m : ℕ) (s : List (A ⊕ Unit)) :
    incoming q e x e (block A m ++ s) =
      (if m % 2 = 0 then x e (block A (m+1) ++ s) else 0) +
      signAct m (laterCuts q e (preCoeff x e (block A m)) s) := by
  have hb (n : ℕ) : block A n ++ [h] = block A (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (h :: ·) ih
  have hx : preCoeff x e (block A m) e (h::s) = x e (block A (m+1) ++ s) := by
    change x e (block A m ++ ([h] ++ s)) = _
    rw [← List.append_assoc,hb]
  rw [incoming_block_raw,alternating_eq,laterCuts,hx]
  by_cases hm : m % 2 = 0 <;> simp [hm,signAct]
  abel

/-- Exactly paper line 2669, plus the signed suffix contribution. P is
specified by the first visit property, not by an arbitrary prefix. -/
theorem incoming_first_block (x : X R V A) (v : V) (p s : List (A ⊕ Unit)) (m : ℕ)
    (h₁ : finish (withH q e) v p = e)
    (h₂ : ∀ l r, l ++ r = p → r ≠ [] → finish (withH q e) v l ≠ e) :
    incoming q e x v (p ++ (block A m ++ s)) =
      signAct (wordDegree (withH q e) p)
        ((if m % 2 = 0 then x v (p ++ (block A (m+1) ++ s)) else 0) +
          signAct m (laterCuts q e (preCoeff x v (p ++ block A m)) s)) := by
  rw [incoming_first_visit q e x v p _ h₁ h₂,incoming_block,pre_pre]
  rfl


theorem incoming_one (x : X R V A) (v : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    incoming q e x v (a::s) =
      (if v = e then x v (h::a::s) else 0) +
      signAct ((withH q e).deg a) (incoming q e (preCoeff x v [a]) ((withH q e).dst a) s) := by
  have hf := incoming_append q e x v [a] s
  change incoming q e x v (a::s) = (atCut q e x v [] (a::s) + 0) +
    signAct (((withH q e).deg a)+0) (incoming q e (preCoeff x v [a]) ((withH q e).dst a) s) at hf
  simpa [atCut,finish,wordDegree, signAct] using hf

theorem incoming_start_congr {x y : X R V A} (v : V) (s : List (A ⊕ Unit))
    (h : ∀ t, x v t = y v t) : incoming q e x v s = incoming q e y v s :=
  incoming_congr q e x y v s fun l r _ => h (l ++ CompletedBarDifferential.h :: r)

theorem incoming_sign (x : X R V A) (n : ℕ) (v : V) (s : List (A ⊕ Unit)) :
    incoming q e (fun u t => signAct n (x u t)) v s =
      signAct n (incoming q e x v s) := by
  by_cases h : n % 2 = 0
  · simp [signAct,h]
  · simp only [signAct,h,if_false]
    exact congrFun (congrFun (map_neg (D₀ q e) x) v) s

theorem sign_involution (n : ℕ) (x : R) : signAct n (signAct n x) = x := by
  by_cases h : n % 2 = 0 <;> simp [signAct,h]

/-- Peel one leading output letter in the two-insertion calculation.
The two choices of which h to insert first around the peeled letter
are deliberately kept separate here. -/
theorem incoming_leading (x : X R V A) (v : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    incoming q e (preCoeff (incoming q e x) v [a]) ((withH q e).dst a) s =
      (if v = e then incoming q e (preCoeff x v [h,a]) ((withH q e).dst a) s else 0) +
      signAct ((withH q e).deg a)
        (incoming q e (incoming q e (preCoeff x v [a])) ((withH q e).dst a) s) := by
  let y : X R V A := if v=e then preCoeff x v [h,a] else 0
  let z : X R V A := fun u t => signAct ((withH q e).deg a) (incoming q e (preCoeff x v [a]) u t)
  have hz : incoming q e (preCoeff (incoming q e x) v [a]) ((withH q e).dst a) s =
      incoming q e (y+z) ((withH q e).dst a) s := by
    apply incoming_start_congr
    intro t
    change incoming q e x v (a::t) = y ((withH q e).dst a) t + z ((withH q e).dst a) t
    rw [incoming_one q e x v a t]
    congr 1
    by_cases hv : v=e <;> simp [y,hv,preCoeff]
  rw [hz]
  change D₀ q e (y+z) _ s = _
  rw [map_add]
  change incoming q e y _ s + incoming q e z _ s = _
  rw [show incoming q e z _ s = signAct ((withH q e).deg a) (incoming q e (incoming q e
      (preCoeff x v [a])) ((withH q e).dst a) s) from incoming_sign q e _ _ _ _]
  congr 1
  by_cases hv : v=e
  · simp [y,hv]
  · simp only [y,hv,if_false]
    exact congrFun (congrFun (map_zero (D₀ q e)) ((withH q e).dst a)) s

/-- Actual d₀²=0 on all completed coefficients, not assumed on the
new path algebra. Induction is on the output word and no finite-support
restriction on x occurs. -/
theorem incoming_sq (x : X R V A) : D₀ q e (D₀ q e x) = 0 := by
  funext v s
  change incoming q e (incoming q e x) v s = 0
  induction s generalizing x v with
  | nil =>
    change D₀ q e (D₀ q e x) v [] = 0
    rw [incoming_empty]
    by_cases hv : v=e
    · subst v
      rw [if_pos rfl]
      change incoming q e x e (h :: []) = 0
      rw [incoming_h_cons]
      change x e [h,h] - (D₀ q e (preCoeff x e [h])) e [] = 0
      rw [incoming_empty,if_pos rfl]
      exact sub_self _
    · exact if_neg hv
  | cons a s ih =>
    rw [incoming_one,incoming_leading,ih _ _,sign_zero,add_zero]
    by_cases hv : v=e
    · subst v
      rw [if_pos rfl,if_pos rfl]
      rw [incoming_h_cons,incoming_one,if_pos rfl,pre_pre]
      change x e (h::h::a::s) -
        (x e (h::h::a::s) + signAct _ (incoming q e (preCoeff x e [h,a]) ((withH q e).dst a) s)) +
          signAct _ (incoming q e (preCoeff x e [h,a]) ((withH q e).dst a) s) = 0
      abel
    · rw [if_neg hv,if_neg hv,sign_zero,zero_add]


section Leibniz

def twist (x : X R V A) : X R V A :=
  fun v s => signAct (wordDegree (withH q e) s) (x v s)

theorem sign_mul_right (n : ℕ) (x y : R) : signAct n (x*y) = signAct n x * y := by
  by_cases h : n % 2 = 0 <;> simp [signAct,h]

omit [DecidableEq V] in
theorem mul_cons (x y : X R V A) (v : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    mul (withH q e) x y v (a::s) = x v [] * y v (a::s) +
      mul (withH q e) (preCoeff x v [a]) y ((withH q e).dst a) s := rfl

omit [DecidableEq V] in
theorem mul_pre_twist (x y : X R V A) (v w : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    mul (withH q e) (preCoeff (twist q e x) v [a]) y w s =
      signAct ((withH q e).deg a) (mul (withH q e) (twist q e (preCoeff x v [a])) y w s) := by
  change sumCuts (fun l r => signAct (wordDegree (withH q e) (a::l)) (x v (a::l))
    * y (finish (withH q e) w l) r) s = _
  rw [mul,← cuts_sign]
  apply sumCuts_congr
  intro l r _
  change signAct (((withH q e).deg a) + wordDegree (withH q e) l) (x v (a::l)) *
      y (finish (withH q e) w l) r = _
  rw [sign_split,sign_mul_right]
  rfl

theorem mul_pre_incoming (x y : X R V A) (v : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    mul (withH q e) (preCoeff (incoming q e x) v [a]) y ((withH q e).dst a) s =
      (if v = e then mul (withH q e) (preCoeff x v [h,a]) y ((withH q e).dst a) s else 0) +
      signAct ((withH q e).deg a)
        (mul (withH q e) (incoming q e (preCoeff x v [a])) y ((withH q e).dst a) s) := by
  simp only [mul]
  rw [← cuts_sign]
  by_cases hv : v=e
  · rw [if_pos hv]
    rw [← sumCuts_add]
    apply sumCuts_congr
    intro l r _
    change incoming q e x v (a::l) * y (finish (withH q e) ((withH q e).dst a) l) r = _
    rw [incoming_one,if_pos hv,_root_.add_mul,sign_mul_right]
    rfl
  · rw [if_neg hv,zero_add]
    apply sumCuts_congr
    intro l r _
    change incoming q e x v (a::l) * y (finish (withH q e) ((withH q e).dst a) l) r = _
    rw [incoming_one,if_neg hv,zero_add,sign_mul_right]

theorem incoming_pre_mul (x y : X R V A) (v : V) (a : A ⊕ Unit) (s : List (A ⊕ Unit)) :
    incoming q e (preCoeff (mul (withH q e) x y) v [a]) ((withH q e).dst a) s =
      x v [] * incoming q e (preCoeff y v [a]) ((withH q e).dst a) s +
      incoming q e (mul (withH q e) (preCoeff x v [a]) y) ((withH q e).dst a) s := by
  let z : X R V A := (x v []) • preCoeff y v [a]
  have hz : incoming q e (preCoeff (mul (withH q e) x y) v [a]) ((withH q e).dst a) s =
      incoming q e (z + mul (withH q e) (preCoeff x v [a]) y) ((withH q e).dst a) s := by
    apply incoming_start_congr
    intro t
    exact mul_cons q e x y v a t
  rw [hz]
  change D₀ q e (z + mul (withH q e) (preCoeff x v [a]) y) _ s = _
  rw [map_add,show z = (x v []) • preCoeff y v [a] from rfl,map_smul]
  rfl

/-- Signed Leibniz for the actual completed path product. The twist is
coefficientwise, so the identity even holds for nonhomogeneous arrays. -/
theorem incoming_mul (x y : X R V A) :
    incoming q e (mul (withH q e) x y) =
      mul (withH q e) (incoming q e x) y +
        mul (withH q e) (twist q e x) (incoming q e y) := by
  funext v s
  change incoming q e (mul (withH q e) x y) v s =
    mul (withH q e) (incoming q e x) y v s + mul (withH q e) (twist q e x) (incoming q e y) v s
  induction s generalizing x y v with
  | nil =>
    change D₀ q e (mul (withH q e) x y) v [] = (D₀ q e x v []) * y v [] +
      x v [] * (D₀ q e y v [])
    rw [incoming_empty,incoming_empty,incoming_empty]
    by_cases hv : v=e
    · rw [if_pos hv,if_pos hv,if_pos hv,mul_cons]
      have hv' : (withH q e).dst (h : A ⊕ Unit) = v := hv.symm
      rw [hv']
      change x v [] * y v [h] + x v [h] * y v [] = _
      exact add_comm _ _
    · simp [hv]
  | cons a s ih =>
    rw [incoming_one,incoming_pre_mul,ih (preCoeff x v [a]) y ((withH q e).dst a),
      ← add_assoc, sign_add_val,sign_add_val,sign_mul_val,
      mul_cons q e (incoming q e x) y v a s, mul_pre_incoming,
      mul_cons q e (twist q e x) (incoming q e y) v a s, mul_pre_twist,
      incoming_one q e y v a s]
    change (if v=e then mul (withH q e) x y v (h::a::s) else 0) + _ =
      (D₀ q e x v []) * y v (a::s) + _ + (x v [] * _ + _)
    rw [incoming_empty,_root_.mul_add]
    by_cases hv : v=e
    · subst v
      simp only [if_true]
      rw [mul_cons q e x y e h (a::s),show (withH q e).dst (h : A ⊕ Unit) = e from rfl,
        mul_cons q e (preCoeff x e [h]) y e a s, pre_pre]
      simp only [preCoeff,List.append_nil,List.cons_append,List.nil_append]
      abel
    · simp only [hv,if_false,zero_mul,mul_zero,zero_add]
      abel

end Leibniz


omit [DecidableEq V] in
theorem twist_homogeneous {n : ℕ} {x : X R V A} (h : Homogeneous (withH q e) n x) :
    twist q e x = fun v s => signAct n (x v s) := by
  funext v s
  by_cases hd : wordDegree (withH q e) s = n
  · simp [twist,hd]
  · simp [twist,h v s hd,sign_zero]

theorem incoming_graded_leibniz {n : ℕ} {x y : X R V A} (h : Homogeneous (withH q e) n x) :
    D₀ q e (mul (withH q e) x y) = mul (withH q e) (D₀ q e x) y +
      mul (withH q e) (fun v s => signAct n (x v s)) (D₀ q e y) := by
  exact (incoming_mul q e x y).trans (by rw [twist_homogeneous q e h]; rfl)

#print axioms incoming_valid
#print axioms incoming_continuous
#print axioms incoming_homogeneous
#print axioms incoming_ground
#print axioms incoming_project
#print axioms incoming_empty
#print axioms incoming_block
#print axioms incoming_first_block
#print axioms incoming_sq
#print axioms incoming_mul
#print axioms incoming_graded_leibniz

end HigherReconstruction.CompletedBarDifferential

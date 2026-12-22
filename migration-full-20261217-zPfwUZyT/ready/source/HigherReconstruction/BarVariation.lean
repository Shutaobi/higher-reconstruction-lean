import HigherReconstruction.BarCoderivation

/-!
# The first variation of the bar defect in the new Postnikov layer

All maps act on the algebraic tensor-word model of BarTriangular.
Work in the suspension convention |sx| = |x|−1. Nonpositive algebras
then have letters of degree ≤−1, while the new layer at depth n is
in degree q=−n−1. We require q≤−2, i.e. n≥1.

The proof of linearity is a calculation, not an axiom:
each finite partition product is expanded; terms meeting the new
layer more than once or having at least three target blocks are
too negative. A singleton correction is killed by minimality, and
in the two-block terms only the cohomological degree-zero side
survives. The projection of the source-side product is handled by
the exact corestriction of the Taylor map.
-/

namespace HigherReconstruction.BarVariation

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation

section Corestriction

variable {k A B : Type*} [Field k]

private theorem word_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Words k A →ₗ[k] M} (basis : ∀ w, f (word w) = g (word w)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  have h : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have he : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [he, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change f (MonoidAlgebra.single i r) = g (MonoidAlgebra.single i r)
  rw [h, map_smul, map_smul, basis]

private theorem eval_word_sum {M : Type*} [AddCommGroup M] [Module k M]
    (D : Words k A →ₗ[k] M) (x : Words k A) :
    D x = x.sum fun w r => r • D (word (FreeMonoid.toList w)) := by
  have hx : x = x.sum (fun w r => r • word (FreeMonoid.toList w)) := by
    calc
      x = x.sum Finsupp.single := (Finsupp.sum_single x).symm
      _ = _ := Finsupp.sum_congr fun w _ => by
        unfold word
        have hw : FreeMonoid.ofList (FreeMonoid.toList w) = w := rfl
        rw [hw, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  exact (congrArg D hx).trans (by rw [map_finsuppSum]; simp only [map_smul])

theorem linear_kill {M : Type*} [AddCommGroup M] [Module k M]
    (D : Words k A →ₗ[k] M) {P : List A → Prop}
    (basis : ∀ w, P w → D (word w) = 0) {x : Words k A} (hx : x ∈ Supported k P) :
    D x = 0 := by
  rw [eval_word_sum, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro w hw
  rw [basis _ ((Finsupp.mem_supported k x).mp hx hw), smul_zero]

private theorem corestrict_letter (x : Letters k A) : corestrict (letter x) = x := by
  have h : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply, letter_single, map_smul, corestrict_word,
      Finsupp.smul_single', mul_one, LinearMap.id_apply]
  exact LinearMap.congr_fun h x

private theorem other_length {x : Words k A} {n : ℕ}
    (hx : x ∈ Supported k (fun w => w.length = n)) (h : n ≠ 1) :
    corestrict x = 0 := by
  apply linear_kill _ (P := fun w => w.length = n) _ hx
  intro w hw
  rw [corestrict_word]
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => exact (h hw.symm).elim
    | cons b w => rfl

/-- The projected map with coefficient f on each nonempty word.
In contrast to expand, there is no partition sum in this map. -/
noncomputable def taylor (f : List A → Letters k B) : Words k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k fun w =>
    match FreeMonoid.toList w with | [] => 0 | a :: l => f (a :: l)

theorem taylor_word (f : List A → Letters k B) (w : List A) :
    taylor f (word w) = match w with | [] => 0 | a :: l => f (a :: l) := by
  let v : FreeMonoid A → Letters k B :=
    fun w => match FreeMonoid.toList w with | [] => 0 | a :: l => f (a :: l)
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v := v) k 1 _).trans (one_smul _ _)

private theorem sum_select {I M : Type*} [DecidableEq I] [AddMonoid M]
    (v : M) (p : I) (l : List I) (nodup : l.Nodup) :
    (l.map fun q => if q = p then v else 0).sum = if p ∈ l then v else 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons, ih hd, List.mem_cons]
    by_cases eq : q = p
    · subst q
      simp [hn]
    · have ne : p ≠ q := Ne.symm eq
      simp [eq, ne]

private theorem corestrict_expand_word (f : List A → Letters k B) (w : List A) :
    corestrict (expand f (word w)) = taylor f (word w) := by
  classical
  cases w with
  | nil => rw [expand_empty, ← word_nil, corestrict_word, taylor_word]
  | cons a r =>
    let w := a :: r
    rw [taylor_word]
    change corestrict (expand f (word w)) = f w
    rw [expand_word, map_list_sum, List.map_map]
    have h : (cuts w).map (corestrict ∘ fun p => (p.map (letter ∘ f)).prod) =
        (cuts w).map (fun p => if p = [w] then f w else 0) := by
      apply List.map_congr_left
      intro p hp
      by_cases eq : p = [w]
      · subst p
        rw [if_pos rfl]
        simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, corestrict_letter]
      · have hn : p.length ≠ 1 := by
          intro hl
          obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
          have hv : v = w := by simpa using (cut_blocks hp).1
          exact eq (congrArg (fun z => [z]) hv)
        rw [if_neg eq]
        exact other_length (product_length f p) hn
    rw [h]
    have hsel := sum_select (f w) [w] (cuts w) (cuts_nodup w)
    have hcut : [w] ∈ cuts w := cuts_exhaustive (by simp) (by simp [w])
    rw [if_pos hcut] at hsel
    exact hsel

/-- The whole Taylor map projects exactly to its input coefficients.
The singleton block [w] occurs once; all other partitions vanish
under projection. -/
theorem corestrict_expand (f : List A → Letters k B) :
    corestrict.comp (expand f) = taylor f :=
  word_ext (corestrict_expand_word f)

theorem taylor_add (f t : List A → Letters k B) :
    taylor (f + t) = taylor f + taylor t := by
  apply word_ext
  intro w
  rw [LinearMap.add_apply, taylor_word, taylor_word, taylor_word]
  cases w <;> simp

theorem taylor_smul (r : k) (f : List A → Letters k B) :
    taylor (r • f) = r • taylor f := by
  apply word_ext
  intro w
  rw [LinearMap.smul_apply, taylor_word, taylor_word]
  cases w <;> simp

end Corestriction


/-! ## Why the nonlinear terms vanish in the suspended grading. -/

section Degrees

variable {k B I : Type*} [Field k]

def Below (k : Type*) [Field k] (h : B → ℤ) (j : ℤ) : Submodule k (Words k B) :=
  Supported k (fun w => degree h w ≤ j)

theorem below_mono {h : B → ℤ} {i j : ℤ} (le : i ≤ j) {x : Words k B}
    (hx : x ∈ Below k h i) : x ∈ Below k h j :=
  supported_imp hx (fun _ hv => hv.trans le)

theorem below_mul {h : B → ℤ} {i j : ℤ} {x y : Words k B}
    (hx : x ∈ Below k h i) (hy : y ∈ Below k h j) : x * y ∈ Below k h (i + j) :=
  supported_mul hx hy fun a b ha hb => by
    rw [degree_append]
    exact add_le_add ha hb

theorem letter_below {h : B → ℤ} {j : ℤ} {x : Letters k B}
    (bound : ∀ a ∈ x.support, h a ≤ j) : letter x ∈ Below k h j := by
  apply combination_mem
  intro a ha
  exact supported_word (by simpa [degree] using bound a ha)

noncomputable def blockProduct (f : I → Letters k B) (p : List I) : Words k B :=
  (p.map (letter ∘ f)).prod

@[simp] theorem blockProduct_nil (f : I → Letters k B) : blockProduct f [] = 1 := rfl

@[simp] theorem blockProduct_cons (f : I → Letters k B) (a : I) (p : List I) :
    blockProduct f (a :: p) = letter (f a) * blockProduct f p := rfl

theorem product_below (h : B → ℤ) (all : ∀ a, h a ≤ -1)
    (f : I → Letters k B) (p : List I) : blockProduct f p ∈ Below k h (-(p.length : ℤ)) := by
  induction p with
  | nil =>
    rw [blockProduct_nil, ← word_nil]
    exact supported_word (by simp [degree])
  | cons a p ih =>
    rw [blockProduct_cons]
    have h₁ : letter (f a) ∈ Below k h (-1) := letter_below (fun b _ => all b)
    have h := below_mul h₁ ih
    apply below_mono _ h
    simp [List.length_cons]

/-- The exact noncommutative telescope bound: every summand of
the difference includes at least one correction of weight ≤q,
and all other factors have weight ≤−1. No linearisation has been
assumed, and intermediate products may contain more than one t. -/
theorem mixed_product_below (h : B → ℤ) (all : ∀ a, h a ≤ -1) (q : ℤ)
    (f t : I → Letters k B) (top : ∀ i a, a ∈ (t i).support → h a ≤ q) (p : List I) :
    blockProduct (f + t) p - blockProduct f p ∈ Below k h (q - (p.length : ℤ) + 1) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [blockProduct_cons, blockProduct_cons, Pi.add_apply, map_add, add_mul]
    have eq :
        letter (f a) * blockProduct (f + t) p + letter (t a) * blockProduct (f + t) p -
          letter (f a) * blockProduct f p =
        letter (t a) * blockProduct (f + t) p +
          letter (f a) * (blockProduct (f + t) p - blockProduct f p) := by
      rw [mul_sub]
      abel
    rw [eq]
    apply (Below k h _).add_mem
    · refine below_mono ?_ (below_mul (letter_below (top a)) (product_below h all (f+t) p))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · have h₁ : letter (f a) ∈ Below k h (-1) := letter_below (fun b _ => all b)
      refine below_mono ?_ (below_mul h₁ ih)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

/-- A homogeneous degree-one map into the target letter space
cannot land below its lowest degree q. -/
theorem low_killed (h : B → ℤ) (q j : ℤ)
    (bottom : ∀ a, q ≤ h a) (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (lt : j + 1 < q) {x : Words k B} (hx : x ∈ Below k h j) : D x = 0 := by
  apply linear_kill _ (P := fun w => degree h w ≤ j) _ hx
  intro w hw
  apply Finsupp.ext
  intro a
  by_contra bad
  have ha : a ∈ (D (word w)).support := Finsupp.mem_support_iff.mpr bad
  have h₁ := one w a ha
  have h₂ := bottom a
  omega

end Degrees


/-! ## The two surviving actions, and the full projected variation. -/

section Variation

variable {k A B I : Type*} [Field k]

/-- The unsuspended degree-zero part is suspended weight −1. -/
noncomputable def degreeZero (h : B → ℤ) : Letters k B →ₗ[k] Letters k B :=
  select fun a => decide (h a = -1)

noncomputable def degreeNeg (h : B → ℤ) : Letters k B →ₗ[k] Letters k B :=
  select fun a => !(decide (h a = -1))

private theorem select_coeff (keep : B → Bool) (x : Letters k B) (a : B) :
    (select keep x) a = if keep a = true then x a else 0 := by
  change (Finsupp.filter _ x) a = _
  rw [Finsupp.filter_apply]

theorem degreeZero_support (h : B → ℤ) (x : Letters k B) {a : B}
    (ha : a ∈ (degreeZero h x).support) : h a = -1 ∧ a ∈ x.support := by
  rw [Finsupp.mem_support_iff, degreeZero, select_coeff] at ha
  split at ha
  next hp =>
    exact ⟨of_decide_eq_true hp, Finsupp.mem_support_iff.mpr ha⟩
  next _ => exact (ha rfl).elim

theorem degreeNeg_bound (h : B → ℤ) (all : ∀ a, h a ≤ -1) (x : Letters k B) :
    letter (degreeNeg h x) ∈ Below k h (-2) := by
  apply letter_below
  intro a ha
  rw [Finsupp.mem_support_iff, degreeNeg, select_coeff] at ha
  split at ha
  next hp =>
    have hi := all a
    have hne : h a ≠ -1 := by
      intro e
      simp [e] at hp
    omega
  next _ => exact (ha rfl).elim

theorem degree_decomposition (h : B → ℤ) (x : Letters k B) :
    x = degreeZero h x + degreeNeg h x :=
  (LinearMap.congr_fun (select_complement (fun a => decide (h a = -1))) x).symm

/-- Exact surviving binary terms. The operator D here is the
projection to cogenerators of the true target bar b′; it acts on the
actual products of singleton tensors. No use of commutativity. -/
theorem binary_change
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (all : ∀ a, h a ≤ -1)
    (bottom : ∀ a, q ≤ h a) (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (a b c d : Letters k B)
    (cq : ∀ a ∈ c.support, h a ≤ q) (dq : ∀ a ∈ d.support, h a ≤ q) :
    D (letter (a+c) * letter (b+d)) - D (letter a * letter b) =
      D (letter c * letter (degreeZero h b)) + D (letter (degreeZero h a) * letter d) := by
  have c_lo := letter_below cq
  have d_lo := letter_below dq
  have cd : D (letter c * letter d) = 0 :=
    low_killed h q (q+q) bottom D one (by omega) (below_mul c_lo d_lo)
  have cNeg : D (letter c * letter (degreeNeg h b)) = 0 :=
    low_killed h q (q-2) bottom D one (by omega) (below_mul c_lo (degreeNeg_bound h all b))
  have negD : D (letter (degreeNeg h a) * letter d) = 0 :=
    low_killed h q (-2+q) bottom D one (by omega) (below_mul (degreeNeg_bound h all a) d_lo)
  have c_read : D (letter c * letter b) = D (letter c * letter (degreeZero h b)) := by
    conv_lhs => rw [degree_decomposition h b]
    rw [map_add, mul_add, map_add, cNeg, add_zero]
  have d_read : D (letter a * letter d) = D (letter (degreeZero h a) * letter d) := by
    conv_lhs => rw [degree_decomposition h a]
    rw [map_add, add_mul, map_add, negD, add_zero]
  simp only [map_add, add_mul, mul_add, cd, c_read, d_read]
  abel

private theorem unary_minimal (D : Words k B →ₗ[k] Letters k B)
    (unary : ∀ a, D (word [a]) = 0) (x : Letters k B) : D (letter x) = 0 := by
  apply linear_kill _ (P := fun w => w.length = 1)
  · intro w hw
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
    exact unary a
  · apply combination_mem
    intro a _
    exact supported_word rfl

noncomputable def survivor (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t : I → Letters k B) : List I → Letters k B
  | [u,v] => D (letter (t u) * letter (degreeZero h (f v))) +
      D (letter (degreeZero h (f u)) * letter (t v))
  | _ => 0

theorem partition_change
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (all : ∀ a, h a ≤ -1)
    (bottom : ∀ a, q ≤ h a) (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, D (word [a]) = 0)
    (f t : I → Letters k B) (top : ∀ i a, a ∈ (t i).support → h a ≤ q) (p : List I) :
    D (blockProduct (f+t) p) - D (blockProduct f p) = survivor D h f t p := by
  cases p with
  | nil => simp [survivor]
  | cons a p =>
    cases p with
    | nil => simp [survivor, unary_minimal D unary]
    | cons b p =>
      cases p with
      | nil =>
        simp only [blockProduct_cons, blockProduct_nil, mul_one, Pi.add_apply, survivor]
        exact binary_change h q deep all bottom D one _ _ _ _ (top a) (top b)
      | cons c p =>
        rw [← map_sub]
        change D _ = 0
        apply low_killed h q _ bottom D one _ (mixed_product_below h all q f t top _)
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega

private theorem sum_sub {I M : Type*} [AddCommGroup M] (l : List I) (f g : I → M) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

/-- Project the first half of b′F−Fb, with *all* tensor partitions
summed exactly once. All terms except survivor have been eliminated. -/
theorem target_change
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (all : ∀ a, h a ≤ -1)
    (bottom : ∀ a, q ≤ h a) (D : Words k B →ₗ[k] Letters k B)
    (one : ∀ w a, a ∈ (D (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, D (word [a]) = 0)
    (f t : List A → Letters k B) (top : ∀ i a, a ∈ (t i).support → h a ≤ q) (w : List A) :
    D (expand (f+t) (word w)) - D (expand f (word w)) =
      ((cuts w).map (survivor D h f t)).sum := by
  rw [expand_word, expand_word, map_list_sum, map_list_sum, List.map_map, List.map_map, sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact partition_change h q deep all bottom D one unary f t top p

/-- The complete formula for the projected change of defect. The
minus source term carries the actual source bar differential; its
Koszul signs are not erased or replaced by an abstract arrow. -/
theorem defect_change
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (all : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (one : ∀ w a, a ∈ ((corestrict.comp b') (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, (corestrict.comp b') (word [a]) = 0)
    (f t : List A → Letters k B) (top : ∀ i a, a ∈ (t i).support → h a ≤ q) (w : List A) :
    corestrict (defect (expand (f+t)) b b' (word w)) -
        corestrict (defect (expand f) b b' (word w)) =
      ((cuts w).map (survivor (corestrict.comp b') h f t)).sum - taylor t (b (word w)) := by
  have h₁ := target_change h q deep all bottom (corestrict.comp b') one unary f t top w
  have h₂ := LinearMap.congr_fun (corestrict_expand (f+t)) (b (word w))
  have h₃ := LinearMap.congr_fun (corestrict_expand f) (b (word w))
  simp only [LinearMap.comp_apply, taylor_add, LinearMap.add_apply] at h₁ h₂ h₃
  simp only [defect, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, h₂, h₃, ← h₁]
  abel

end Variation


section Linearity

variable {k A B I : Type*} [Field k]

theorem survivor_add (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t s : I → Letters k B) (p : List I) :
    survivor D h f (t+s) p = survivor D h f t p + survivor D h f s p := by
  cases p with
  | nil => simp [survivor]
  | cons a p =>
    cases p with
    | nil => simp [survivor]
    | cons b p =>
      cases p with
      | nil =>
        simp only [survivor, Pi.add_apply, map_add, add_mul, mul_add]
        abel
      | cons c p => simp [survivor]

theorem survivor_smul (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t : I → Letters k B) (r : k) (p : List I) :
    survivor D h f (r • t) p = r • survivor D h f t p := by
  cases p with
  | nil => simp [survivor]
  | cons a p =>
    cases p with
    | nil => simp [survivor]
    | cons b p =>
      cases p with
      | nil => simp [survivor, smul_add]
      | cons c p => simp [survivor]

private theorem sum_smul {I M : Type*} [AddCommGroup M] [Module k M] (l : List I)
    (f : I → M) (r : k) : (l.map fun i => r • f i).sum = r • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [smul_add, ih]

/-- The actual projected first variation is a linear map of the
coefficient correction. This definition makes sense on *all*
coefficient arrays; its equality with the difference of defects is
proved below on top-layer arrays, where higher terms vanish. -/
noncomputable def linearized (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (b : Words k A →ₗ[k] Words k A) (f : List A → Letters k B) :
    (List A → Letters k B) →ₗ[k] (List A → Letters k B) where
  toFun t w := ((cuts w).map (survivor D h f t)).sum - taylor t (b (word w))
  map_add' t s := by
    funext w
    change ((cuts w).map (survivor D h f (t+s))).sum - taylor (t+s) (b (word w)) = _
    have e : ((cuts w).map (survivor D h f (t+s))) =
        ((cuts w).map fun p => survivor D h f t p + survivor D h f s p) :=
      List.map_congr_left fun p _ => survivor_add D h f t s p
    rw [e, List.sum_map_add]
    simp only [Pi.add_apply, taylor_add, LinearMap.add_apply]
    abel
  map_smul' r t := by
    funext w
    change ((cuts w).map (survivor D h f (r • t))).sum - taylor (r • t) (b (word w)) = _
    have e : ((cuts w).map (survivor D h f (r • t))) =
        ((cuts w).map fun p => r • survivor D h f t p) :=
      List.map_congr_left fun p _ => survivor_smul D h f t r p
    rw [e, sum_smul]
    simp only [Pi.smul_apply, taylor_smul, LinearMap.smul_apply, smul_sub, RingHom.id_apply]

theorem projected_variation
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (all : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (one : ∀ w a, a ∈ ((corestrict.comp b') (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, (corestrict.comp b') (word [a]) = 0)
    (f t : List A → Letters k B) (top : ∀ i a, a ∈ (t i).support → h a ≤ q) :
    (fun w => corestrict (defect (expand (f+t)) b b' (word w)) -
        corestrict (defect (expand f) b b' (word w))) =
      linearized (corestrict.comp b') h b f t := by
  funext w
  exact defect_change h q deep all bottom b b' one unary f t top w

end Linearity


/-! ## The degree-zero argument is the first or last singleton. -/

section Endpoints

variable {k A B : Type*} [Field k]

theorem degree_le_length (g : A → ℤ) (all : ∀ a, g a ≤ -1) (w : List A) :
    degree g w ≤ -(w.length : ℤ) := by
  induction w with
  | nil => simp [degree]
  | cons a w ih =>
    have h := all a
    change g a + degree g w ≤ -((w.length + 1 : ℕ) : ℤ)
    omega

/-- For a degree-zero Taylor map the weight −1 output of a
nonempty block is nonzero only on a weight −1 singleton. -/
theorem degreeZero_singleton (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {w : List A} (nonempty : w ≠ []) (nz : degreeZero h (f w) ≠ 0) :
    ∃ a, w = [a] ∧ g a = -1 := by
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr nz
  obtain ⟨h₁,h₂⟩ := degreeZero_support h (f w) hx
  have hw : degree g w = -1 := (grade w nonempty x h₂).symm.trans h₁
  have bound := degree_le_length g all w
  have pos := List.length_pos_iff.mpr nonempty
  have one : w.length = 1 := by omega
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
  exact ⟨a,rfl,by simpa [degree] using hw⟩

noncomputable def onLeft (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t : List A → Letters k B) : List (List A) → Letters k B
  | [u,v] => D (letter (degreeZero h (f u)) * letter (t v))
  | _ => 0

noncomputable def onRight (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t : List A → Letters k B) : List (List A) → Letters k B
  | [u,v] => D (letter (t u) * letter (degreeZero h (f v)))
  | _ => 0

private theorem survivor_sides (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (f t : List A → Letters k B) (p : List (List A)) :
    survivor D h f t p = onRight D h f t p + onLeft D h f t p := by
  cases p with
  | nil => simp [survivor, onRight, onLeft]
  | cons u p =>
    cases p with
    | nil => simp [survivor, onRight, onLeft]
    | cons v p => cases p <;> simp [survivor, onRight, onLeft]

private theorem sum_single_cut (F : List (List A) → Letters k B) {w : List A}
    {p : List (List A)} (hp : p ∈ cuts w)
    (kill : ∀ s ∈ cuts w, s ≠ p → F s = 0) :
    ((cuts w).map F).sum = F p := by
  classical
  have e : (cuts w).map F = (cuts w).map (fun s => if s = p then F p else 0) := by
    apply List.map_congr_left
    intro s hs
    by_cases h : s = p
    · subst s
      rw [if_pos rfl]
    · rw [kill s hs h, if_neg h]
  rw [e]
  have hh := sum_select (F p) p (cuts w) (cuts_nodup w)
  rw [if_pos hp] at hh
  exact hh

theorem left_endpoint (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ)
    (f t : List A → Letters k B) (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (a : A) (r : List A) (hr : r ≠ []) :
    ((cuts (a :: r)).map (onLeft D h f t)).sum =
      D (letter (degreeZero h (f [a])) * letter (t r)) := by
  have cut : [[a], r] ∈ cuts (a :: r) :=
    cuts_exhaustive (by simp) (by simp [hr])
  apply sum_single_cut _ cut
  intro p hp neq
  obtain ⟨flat,noEmpty⟩ := cut_blocks hp
  cases p with
  | nil => simp [onLeft]
  | cons u p =>
    cases p with
    | nil => simp [onLeft]
    | cons v p =>
      cases p with
      | nil =>
        simp only [onLeft]
        by_cases z : degreeZero h (f u) = 0
        · simp [z]
        · obtain ⟨a',rfl,_⟩ := degreeZero_singleton f g h all grade
            (noEmpty u (by simp)) z
          have same : a' = a ∧ v = r := by simpa using flat
          exact (neq (by simp [same.1,same.2])).elim
      | cons s p => simp [onLeft]

theorem right_endpoint (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ)
    (f t : List A → Letters k B) (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (u : List A) (z : A) (hu : u ≠ []) :
    ((cuts (u ++ [z])).map (onRight D h f t)).sum =
      D (letter (t u) * letter (degreeZero h (f [z]))) := by
  have cut : [u,[z]] ∈ cuts (u ++ [z]) :=
    cuts_exhaustive (by simp) (by simp [hu])
  apply sum_single_cut _ cut
  intro p hp neq
  obtain ⟨flat,noEmpty⟩ := cut_blocks hp
  cases p with
  | nil => simp [onRight]
  | cons l p =>
    cases p with
    | nil => simp [onRight]
    | cons r p =>
      cases p with
      | nil =>
        simp only [onRight]
        by_cases hz : degreeZero h (f r) = 0
        · simp [hz]
        · obtain ⟨z',rfl,_⟩ := degreeZero_singleton f g h all grade
            (noEmpty r (by simp)) hz
          have flat' : l ++ [z'] = u ++ [z] := by simpa using flat
          have len : l.length = u.length := by
            have e := congrArg List.length flat'
            simpa using e
          obtain ⟨rfl,eq⟩ := List.append_inj flat' len
          have he : z' = z := by simpa using eq
          exact (neq (by simp [he])).elim
      | cons s p => simp [onRight]

/-- After repartitioning, the only two possible target terms are
the true ends of the source word, not arbitrary internal singletons. -/
theorem survivors_endpoints (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ)
    (f t : List A → Letters k B) (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    ((cuts (a :: r)).map (survivor D h f t)).sum =
      D (letter (t u) * letter (degreeZero h (f [z]))) +
        D (letter (degreeZero h (f [a])) * letter (t r)) := by
  have hl := left_endpoint D h g f t all grade a r hr
  have hR := right_endpoint D h g f t all grade u z hu
  rw [← split] at hR
  have e : (cuts (a :: r)).map (survivor D h f t) =
      (cuts (a :: r)).map (fun p => onRight D h f t p + onLeft D h f t p) :=
    List.map_congr_left fun p _ => survivor_sides D h f t p
  rw [e, List.sum_map_add, hR, hl]

end Endpoints


/-! ## Suspension signs for the actual two endpoint multiplications. -/

section Signs

variable {k A B : Type*} [Field k]

noncomputable def parityLetter (h : B → ℤ) : Letters k B →ₗ[k] Letters k B :=
  corestrict.comp ((parity h).comp letter)

theorem parityLetter_grade (h : B → ℤ) (j : ℤ) (x : Letters k B)
    (hom : ∀ a ∈ x.support, h a = j) : parityLetter h x = koszulSign k j • x := by
  change corestrict (parity h (letter x)) = _
  rw [parity_grade (letter_grade hom), map_smul, corestrict_letter]

private theorem parityLetter_single (h : B → ℤ) (a : B) :
    parityLetter h (Finsupp.single a (1:k)) = koszulSign k (h a) • Finsupp.single a 1 :=
  parityLetter_grade h (h a) _ fun b hb => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    rfl

/-- The sole sign assumption here is the *basis formula defining b₂*
under b₂=s m₂(s⁻¹⊗s⁻¹): Koszul sign on the first suspended letter.
The extension to two arbitrary vectors is justified by bilinearity,
not an assumption that new-layer actions already behave as desired. -/
theorem signed_binary (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (basis : ∀ a b : B, D (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (x y : Letters k B) :
    D (letter x * letter y) = m₂ (parityLetter h x) y := by
  let L := ((LinearMap.mul k (Words k B)).compl₁₂ letter letter).compr₂ D
  let R := m₂.comp (parityLetter h)
  change L x y = R x y
  have e : L = R := by
    apply Finsupp.lhom_ext
    intro a r
    apply Finsupp.lhom_ext
    intro b s
    have ha : r • (Finsupp.single a (1:k)) = Finsupp.single a r := by
      rw [Finsupp.smul_single',mul_one]
    have hb : s • (Finsupp.single b (1:k)) = Finsupp.single b s := by
      rw [Finsupp.smul_single',mul_one]
    rw [← ha, ← hb]
    simp only [map_smul, LinearMap.smul_apply]
    have e₀ : L (Finsupp.single a 1) (Finsupp.single b 1) =
        R (Finsupp.single a 1) (Finsupp.single b 1) := by
      simp only [L, R, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        letter_single, one_smul, parityLetter_single]
      change D (word (k:=k) [a] * word [b]) =
        m₂ (koszulSign k (h a) • Finsupp.single a 1) (Finsupp.single b 1)
      rw [← word_append]
      simp only [map_smul, LinearMap.smul_apply]
      exact basis _ _
    rw [e₀]
  rw [e]

theorem signed_defect_endpoints
    (h : B → ℤ) (q : ℤ) (deep : q ≤ -2) (upper : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (g : A → ℤ) (all : ∀ a, g a ≤ -1)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (one : ∀ w a, a ∈ ((corestrict.comp b') (word w)).support → h a = degree h w + 1)
    (unary : ∀ a, (corestrict.comp b') (word [a]) = 0)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (binary : ∀ a b : B, (corestrict.comp b') (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (f t : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ i a, a ∈ (t i).support → h a = q)
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    corestrict (defect (expand (f+t)) b b' (word (a :: r))) -
        corestrict (defect (expand f) b b' (word (a :: r))) =
      koszulSign k q • m₂ (t u) (degreeZero h (f [z])) -
        m₂ (degreeZero h (f [a])) (t r) - taylor t (b (word (a :: r))) := by
  rw [defect_change h q deep upper bottom b b' one unary f t (fun i a ha => (top i a ha).le),
    survivors_endpoints _ h g f t all grade a r u z hr hu split,
    signed_binary _ h m₂ binary, signed_binary _ h m₂ binary,
    parityLetter_grade h q _ (top u), parityLetter_grade h (-1) _
      (fun b hb => (degreeZero_support h (f [a]) hb).1)]
  have es : koszulSign k (-1) = -1 := by unfold koszulSign; rw [if_neg (by decide)]
  rw [es]
  simp only [map_smul, LinearMap.smul_apply, neg_one_smul, map_neg, LinearMap.neg_apply,
    sub_eq_add_neg]

end Signs


/-! ## Concrete source insertion and its prefix sign. -/

section Source

variable {k A B : Type*} [Field k]

abbrev ThreePieces (A : Type*) := List A × List A × List A

/-- Consecutive insertion sites. The middle word is nonempty because
the bar differential is uncurved; no arity-zero insertion is counted. -/
def insertionSites (w : List A) : List (ThreePieces A) :=
  (splits w).flatMap fun (l,s) =>
    ((splits s).filter (fun t => !t.1.isEmpty)).map (fun (m,r) => (l,m,r))

theorem mem_insertionSites {w l m r : List A} :
    (l,m,r) ∈ insertionSites w ↔ l ++ m ++ r = w ∧ m ≠ [] := by
  constructor
  · intro e
    obtain ⟨⟨l',s⟩, hs, e⟩ := List.mem_flatMap.mp e
    obtain ⟨⟨m',r'⟩, hm, he⟩ := List.mem_map.mp e
    obtain ⟨rfl, hr⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
    obtain ⟨hm,hep⟩ := List.mem_filter.mp hm
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, mem_splits.mp hm, mem_splits.mp hs]
    · intro h
      simp [h] at hep
  · rintro ⟨e,nonempty⟩
    apply List.mem_flatMap.mpr
    refine ⟨(l,m++r), mem_splits.mpr (by simpa [List.append_assoc] using e), ?_⟩
    apply List.mem_map.mpr
    refine ⟨(m,r), List.mem_filter.mpr ⟨mem_splits.mpr rfl, ?_⟩, rfl⟩
    cases m with
    | nil => exact (nonempty rfl).elim
    | cons a m => rfl

theorem insertionSites_nodup (w : List A) : (insertionSites w).Nodup := by
  rw [insertionSites, List.nodup_flatMap]
  constructor
  · intro ⟨l,s⟩ _
    exact ((splits_nodup s).filter _).map fun ⟨_,_⟩ ⟨_,_⟩ h => (Prod.mk.inj h).2
  · apply (splits_nodup w).imp
    intro ⟨l,s⟩ ⟨l',s'⟩ ne
    apply List.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨⟨m,r⟩, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨m',r'⟩, hm', he⟩ := List.mem_map.mp hx'
    obtain ⟨rfl,hs⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact ne (Prod.ext rfl ((mem_splits.mp (List.mem_filter.mp hm).1).symm.trans
      (mem_splits.mp (List.mem_filter.mp hm').1)))

/-- Standard signed insertion of a degree-one suspended Taylor
operation past the prefix. The sign is defined on internal degree. -/
noncomputable def insertAt (g : A → ℤ) (ops : List A → Letters k A)
    (p : ThreePieces A) : Words k A :=
  koszulSign k (degree g p.1) • (word p.1 * letter (ops p.2.1) * word p.2.2)

noncomputable def insertionBar (g : A → ℤ) (ops : List A → Letters k A) : Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun i =>
    ((insertionSites (FreeMonoid.toList i)).map (insertAt g ops)).sum

theorem insertionBar_word (g : A → ℤ) (ops : List A → Letters k A) (w : List A) :
    insertionBar g ops (word w) = ((insertionSites w).map (insertAt g ops)).sum := by
  let v : FreeMonoid A → Words k A :=
    fun i => ((insertionSites (FreeMonoid.toList i)).map (insertAt g ops)).sum
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v := v) k 1 _).trans (one_smul _ _)

/-- If the source differential is represented by its usual insertion
extension, the source-side term is the explicit finite Hochschild
insertion sum. This theorem does not assume that any operations ops
are automatically a square-zero codifferential. -/
theorem insertion_term (t : List A → Letters k B) (g : A → ℤ) (ops : List A → Letters k A)
    (w : List A) :
    taylor t (insertionBar g ops (word w)) =
      ((insertionSites w).map fun p => koszulSign k (degree g p.1) •
        taylor t (word p.1 * letter (ops p.2.1) * word p.2.2)).sum := by
  rw [insertionBar_word, map_list_sum, List.map_map]
  simp only [Function.comp_def, insertAt, map_smul]

end Source


/-! ## Boundary of the result: q = −1 really permits a quadratic term. -/

section Control

variable {k : Type*} [Field k]

/-- A one-letter test on a fixed length-two input. This is not
asserted to come from an NCCR or the hypotheses of Lemma 4.5 at n≥1.
It checks that the excluded numerical case has an actual quadratic
contribution in the tensor-word calculation. -/
noncomputable def qMinusOneCorrection : List Unit → Letters k Unit
  | [()] => Finsupp.single () 1
  | _ => 0

noncomputable def qMinusOneBinary : Words k Unit →ₗ[k] Letters k Unit :=
  (Finsupp.lsingle ()).comp (coeff [(),()])

theorem qMinusOne_quadratic :
    qMinusOneBinary (expand (0 + qMinusOneCorrection) (word (k:=k) [(),()])) -
      qMinusOneBinary (expand (0 : List Unit → Letters k Unit) (word [(),()])) =
        Finsupp.single () 1 := by
  have cutsTwo : cuts [(),()] = [[[()],[()]], [[(),()]]] := rfl
  have whole : expand (qMinusOneCorrection (k:=k)) (word [(),()]) = word [(),()] := by
    rw [expand_word, cutsTwo]
    have e : (word (k:=k) [()] * word [()]) = word [(),()] := (word_append [()] [()]).symm
    simp [qMinusOneCorrection, e]
  have zer : expand (0 : List Unit → Letters k Unit) (word [(),()]) = 0 := by
    rw [expand_word, cutsTwo]
    simp
  rw [zero_add,whole,zer,map_zero,sub_zero]
  change (Finsupp.lsingle (M:=k) (R:=k) ()) (coeff (k:=k) [(),()] (word [(),()])) =
    Finsupp.single () (1:k)
  rw [coeff_word,if_pos rfl,Finsupp.lsingle_apply]

theorem qMinusOne_linear_part_zero :
    (((cuts ([(),()] : List Unit)).map
      (survivor qMinusOneBinary (fun _ : Unit => -1)
        (0 : List Unit → Letters k Unit) qMinusOneCorrection)).sum) = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  cases p with
  | nil => simp [survivor]
  | cons a p =>
    cases p with
    | nil => simp [survivor]
    | cons b p => cases p <;> simp [survivor]

end Control

#print axioms corestrict_expand
#print axioms mixed_product_below
#print axioms low_killed
#print axioms binary_change
#print axioms partition_change
#print axioms defect_change
#print axioms linearized
#print axioms projected_variation
#print axioms degreeZero_singleton
#print axioms survivors_endpoints
#print axioms signed_binary
#print axioms signed_defect_endpoints
#print axioms mem_insertionSites
#print axioms insertionSites_nodup
#print axioms insertion_term
#print axioms qMinusOne_quadratic
#print axioms qMinusOne_linear_part_zero

end HigherReconstruction.BarVariation


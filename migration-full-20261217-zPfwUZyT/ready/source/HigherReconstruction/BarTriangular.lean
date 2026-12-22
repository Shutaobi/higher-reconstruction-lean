import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Triangular inversion on actual bar tensor words

For a chosen homogeneous basis A of the suspended space, words in A
are the basis of the algebraic tensor coalgebra. The monoid-algebra
multiplication below is merely concatenation, used to assemble the
outputs on successive blocks; a Taylor map need not preserve it.

The unary extension applies the unary coefficient to each singleton.
All other Taylor terms land in shorter word length. The inverse of the
resulting linear map uses a geometric series on the finite word-length
filtration of each individual input; no infinite sums or completeness
hypotheses occur. This verifies a concrete part of the bar-inverse
steps in Theorem 4.3 (TeX 1988–1994 and 2008–2013 of the 15 December manuscript).
-/

namespace HigherReconstruction.BarTriangular

abbrev Letters (k A : Type*) [Zero k] := A →₀ k
abbrev Words (k A : Type*) [Semiring k] := MonoidAlgebra k (FreeMonoid A)

section Words

variable {k A B C : Type*} [Field k]

noncomputable def word (w : List A) : Words k A :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

theorem word_nil : word (k := k) ([] : List A) = 1 := rfl

theorem word_append (a b : List A) :
    word (k := k) (a ++ b) = word a * word b := by
  rw [word, word, word, MonoidAlgebra.single_mul_single, mul_one]
  rfl

noncomputable def letter : Letters k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun a => word [a]

@[simp] theorem letter_single (a : A) (r : k) :
    letter (Finsupp.single a r) = r • word [a] :=
  Finsupp.linearCombination_single k r a

/-- Strict upper bound on word length. This is a genuine subspace of
finite-support vectors, not an input predicate of an abstract category. -/
def Short (k A : Type*) [Field k] (n : ℕ) : Submodule k (Words k A) :=
  Finsupp.supported k k {w | (FreeMonoid.toList w).length < n}

theorem mem_short {n : ℕ} {x : Words k A} :
    x ∈ Short k A n ↔ ∀ w ∈ x.support, (FreeMonoid.toList w).length < n :=
  Finsupp.mem_supported k x

theorem short_mono {n m : ℕ} (h : n ≤ m) : Short k A n ≤ Short k A m :=
  Finsupp.supported_mono fun _ e => lt_of_lt_of_le e h

theorem short_zero {x : Words k A} (h : x ∈ Short k A 0) : x = 0 := by
  ext w
  by_contra h'
  exact (Nat.not_lt_zero _) (mem_short.mp h w (Finsupp.mem_support_iff.mpr (by simpa using h')))

theorem word_short {n : ℕ} (w : List A) (h : w.length < n) : word (k := k) w ∈ Short k A n := by
  refine mem_short.mpr fun z hz => ?_
  have hz' := Finsupp.support_single_subset (a := FreeMonoid.ofList w) (b := (1 : k)) hz
  have hEq : z = FreeMonoid.ofList w := Finset.mem_singleton.mp hz'
  simpa [hEq] using h

theorem every_word_sum_is_short (x : Words k A) :
    x ∈ Short k A (x.support.sup (fun w => (FreeMonoid.toList w).length) + 1) := by
  apply mem_short.mpr
  intro w hw
  exact Nat.lt_succ_of_le (Finset.le_sup hw)

/-- Linear combinations stay within a subspace if every *supported*
term does. This does not assume anything about zero coefficients. -/
theorem combination_mem {I M : Type*} [AddCommGroup M] [Module k M]
    (V : Submodule k M) (f : I → M) (x : I →₀ k)
    (h : ∀ w ∈ x.support, f w ∈ V) :
    Finsupp.linearCombination k f x ∈ V := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact V.sum_mem fun w hw => V.smul_mem _ (h w hw)

theorem map_mem_of_single {V : Submodule k (Words k B)} (f : Words k A →ₗ[k] Words k B)
    (x : Words k A) (h : ∀ w ∈ x.support, f (MonoidAlgebra.single w 1) ∈ V) :
    f x ∈ V := by
  have write : x = Finsupp.linearCombination k (fun w => MonoidAlgebra.single w 1) x := by
    rw [Finsupp.linearCombination_apply]
    calc
      x = Finsupp.sum x Finsupp.single := (Finsupp.sum_single x).symm
      _ = _ := Finsupp.sum_congr fun i _ => by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have mapLC : f.comp (Finsupp.linearCombination k (fun w => MonoidAlgebra.single w 1)) =
      Finsupp.linearCombination k (fun w => f (MonoidAlgebra.single w 1)) := by
    apply Finsupp.lhom_ext
    intro w r
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
  have hm := congrArg f write
  rw [hm]
  change (f.comp _) x ∈ V
  rw [mapLC]
  exact combination_mem _ _ _ h

theorem letter_short (x : Letters k A) : letter x ∈ Short k A 2 :=
  combination_mem _ _ _ fun i _ => word_short [i] (by simp)

theorem mul_short (p q : ℕ) {x y : Words k A}
    (hx : x ∈ Short k A (p + 1)) (hy : y ∈ Short k A (q + 1)) :
    x * y ∈ Short k A (p + q + 1) := by
  classical
  apply (Finsupp.mem_supported' k _).mpr
  intro w hw
  change ¬ (FreeMonoid.toList w).length < p + q + 1 at hw
  rw [MonoidAlgebra.mul_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have h₁ := mem_short.mp hx i hi
  have h₂ := mem_short.mp hy j hj
  have hne : i * j ≠ w := by
    intro he
    rw [← he, FreeMonoid.toList_mul, List.length_append] at hw
    omega
  simp [hne]

theorem product_short {I : Type*} (f : I → Letters k A) (l : List I) :
    (l.map (letter ∘ f)).prod ∈ Short k A (l.length + 1) := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, word_nil] using
      word_short (k := k) ([] : List A) (n := 1) (by simp)
  | cons i l ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm 1 l.length] using
      mul_short 1 l.length (letter_short (f i)) ih

end Words


/-! ## Diagonal: tensor powers of the unary map. -/

section Diagonal

variable {k A B C : Type*} [Field k]

noncomputable def diagonal (f : Letters k A →ₗ[k] Letters k B) : Words k A →ₐ[k] Words k B :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun a => letter (f (Finsupp.single a 1)))

theorem diagonal_word (f : Letters k A →ₗ[k] Letters k B) (w : List A) :
    diagonal f (word w) = (w.map fun a => letter (f (Finsupp.single a 1))).prod := by
  rw [diagonal, word, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_apply]
  rfl

@[simp] theorem diagonal_letter (f : Letters k A →ₗ[k] Letters k B) (x : Letters k A) :
    diagonal f (letter x) = letter (f x) := by
  have eq : (diagonal f).toLinearMap.comp letter = letter.comp f := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, letter_single, map_smul,
      diagonal_word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← map_smul, ← map_smul, Finsupp.smul_single', mul_one]
  exact congrArg (fun g : Letters k A →ₗ[k] Words k B => g x) eq

private theorem wordAlg_ext {f g : Words k A →ₐ[k] Words k B}
    (hf : ∀ a : A, f (word [a]) = g (word [a])) : f = g := by
  apply MonoidAlgebra.algHom_ext'
  apply FreeMonoid.hom_eq
  exact hf

@[simp] theorem diagonal_id : diagonal (LinearMap.id : Letters k A →ₗ[k] Letters k A) =
    AlgHom.id k (Words k A) := by
  apply wordAlg_ext
  intro a
  simp only [diagonal_word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    LinearMap.id_apply, letter_single, one_smul, AlgHom.id_apply]

theorem diagonal_comp (f : Letters k A →ₗ[k] Letters k B) (g : Letters k B →ₗ[k] Letters k C) :
    (diagonal g).comp (diagonal f) = diagonal (g.comp f) := by
  apply wordAlg_ext
  intro a
  simp only [AlgHom.comp_apply, diagonal_word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, diagonal_letter, LinearMap.comp_apply]

noncomputable def diagonalIso (u : Letters k A ≃ₗ[k] Letters k B) : Words k A ≃ₗ[k] Words k B where
  toLinearMap := (diagonal u.toLinearMap).toLinearMap
  invFun := diagonal u.symm.toLinearMap
  left_inv x := by
    change ((diagonal u.symm.toLinearMap).comp (diagonal u.toLinearMap)) x = x
    rw [diagonal_comp]
    have h : u.symm.toLinearMap.comp u.toLinearMap = LinearMap.id :=
      LinearMap.ext u.symm_apply_apply
    rw [h, diagonal_id]
    rfl
  right_inv x := by
    change ((diagonal u.toLinearMap).comp (diagonal u.symm.toLinearMap)) x = x
    rw [diagonal_comp]
    have h : u.toLinearMap.comp u.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext u.apply_symm_apply
    rw [h, diagonal_id]
    rfl

theorem diagonal_short (f : Letters k A →ₗ[k] Letters k B) {n : ℕ} {x : Words k A}
    (hx : x ∈ Short k A n) : diagonal f x ∈ Short k B n := by
  apply map_mem_of_single (diagonal f).toLinearMap x
  intro w hw
  have h : (FreeMonoid.toList w).length < n := mem_short.mp hx _ hw
  change diagonal f (word (FreeMonoid.toList w)) ∈ Short k B n
  rw [diagonal_word]
  exact short_mono (Nat.succ_le_of_lt h)
    (product_short (fun a => f (Finsupp.single a 1)) (FreeMonoid.toList w))

end Diagonal


/-! ## All consecutive partitions into nonempty blocks. -/

section Partitions

variable {A : Type*}

/-- The all-singleton partition. -/
def atoms (w : List A) : List (List A) := w.map (fun x => [x])

/-- Either make a new front block or extend the current front block. -/
def prepend (a : A) : List (List A) → List (List (List A))
  | [] => [[[a]]]
  | p :: ps => [[a] :: p :: ps, (a :: p) :: ps]

def mergeFront (a : A) : List (List A) → List (List (List A))
  | [] => []
  | p :: ps => [(a :: p) :: ps]

/-- Partitions with at least one merge. -/
def otherCuts : List A → List (List (List A))
  | [] => []
  | a :: w => mergeFront a (atoms w) ++ (otherCuts w).flatMap (prepend a)

def cuts (w : List A) : List (List (List A)) := atoms w :: otherCuts w

@[simp] theorem cuts_nil : cuts ([] : List A) = [[]] := rfl

theorem cuts_cons (a : A) (w : List A) :
    cuts (a :: w) = (cuts w).flatMap (prepend a) := by
  cases w <;> rfl

theorem prepend_length {a : A} {x y : List (List A)} (h : y ∈ prepend a x) :
    y.length ≤ x.length + 1 := by
  cases x with
  | nil =>
    have hy : y = [[a]] := by simpa [prepend] using h
    subst y
    simp
  | cons b bs =>
    simp only [prepend, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp

theorem otherCuts_short {w : List A} {p : List (List A)} (h : p ∈ otherCuts w) :
    p.length < w.length := by
  induction w generalizing p with
  | nil => simp [otherCuts] at h
  | cons a w ih =>
    rw [otherCuts, List.mem_append] at h
    rcases h with h | h
    · cases w with
      | nil => simp [mergeFront, atoms] at h
      | cons b bs =>
        have hp : p = [a,b] :: atoms bs := by
          simpa [atoms, mergeFront] using h
        simp [hp, atoms]
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp h
      have h₁ := prepend_length hp
      have h₂ := ih hq
      simpa only [List.length_cons] using
        (show p.length < w.length + 1 by omega)

/-- Every enumerated partition really consists of nonempty blocks of w. -/
theorem cut_blocks {w : List A} {p : List (List A)} (h : p ∈ cuts w) :
    p.flatten = w ∧ ∀ b ∈ p, b ≠ [] := by
  induction w generalizing p with
  | nil =>
    simp only [cuts_nil, List.mem_singleton] at h
    subst p
    simp
  | cons a w ih =>
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp (cuts_cons a w ▸ h)
    obtain ⟨hw, nonempty⟩ := ih hq
    cases q with
    | nil =>
      have hq' : p = [[a]] := by simpa [prepend] using hp
      subst p
      simp_all
    | cons b bs =>
      simp only [prepend, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp [hw], by simpa using nonempty⟩
      · refine ⟨by simpa using congrArg (List.cons a) hw, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.cons_ne_nil _ _
        · exact nonempty _ (List.mem_cons_of_mem b hc)

/-- Conversely every ordered nonempty-block partition occurs. -/
theorem cuts_exhaustive {w : List A} {p : List (List A)}
    (hw : p.flatten = w) (nonempty : ∀ b ∈ p, b ≠ []) : p ∈ cuts w := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => simp
    | cons b bs =>
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hw
      exact (nonempty b (by simp) hw.1).elim
  | cons a w ih =>
    cases p with
    | nil => simp at hw
    | cons b bs =>
      cases b with
      | nil => exact (nonempty [] (by simp) rfl).elim
      | cons c cs =>
        have he : c = a ∧ cs ++ bs.flatten = w := by simpa using hw
        obtain ⟨rfl, he⟩ := he
        rw [cuts_cons]
        apply List.mem_flatMap.mpr
        cases cs with
        | nil =>
          have nb : w = bs.flatten := by simpa using he.symm
          refine ⟨bs, ih nb.symm (fun x hx => nonempty x (by simp [hx])), ?_⟩
          cases bs <;> simp [prepend]
        | cons d ds =>
          refine ⟨(d :: ds) :: bs, ih (by simpa using he) ?_, by simp [prepend]⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.cons_ne_nil _ _
          · exact nonempty x (by simp [hx])

/-- Dropping the first letter of a partition produced by prepend
recovers the preceding partition. -/
def removeHead : List (List A) → List (List A)
  | [] => []
  | [] :: bs => bs
  | (_ :: []) :: bs => bs
  | (_ :: b :: cs) :: bs => (b :: cs) :: bs

theorem removeHead_prepend {a : A} {p q : List (List A)}
    (h : p ∈ prepend a q) (hne : ∀ b ∈ q, b ≠ []) : removeHead p = q := by
  cases q with
  | nil =>
    have hp : p = [[a]] := by simpa [prepend] using h
    subst p
    rfl
  | cons b bs =>
    cases b with
    | nil => exact (hne [] (by simp) rfl).elim
    | cons c cs =>
      simp only [prepend, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl

theorem cuts_nodup (w : List A) : (cuts w).Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [cuts_cons, List.nodup_flatMap]
    constructor
    · intro p hp
      have h := (cut_blocks hp).2
      cases p with
      | nil => simp [prepend]
      | cons b bs =>
        cases b with
        | nil => exact (h [] (by simp) rfl).elim
        | cons c cs => simp [prepend]
    · apply List.Pairwise.imp_of_mem (S := fun p q => (prepend a p).Disjoint (prepend a q)) _ ih
      intro p q hp hq ne
      apply List.disjoint_left.mpr
      intro x hx hx'
      exact ne ((removeHead_prepend hx (cut_blocks hp).2).symm.trans
        (removeHead_prepend hx' (cut_blocks hq).2))

end Partitions


/-! ## The actual Taylor extension and its shorter-word error. -/

section Taylor

variable {k A B : Type*} [Field k]

/-- The supplied Taylor coefficients evaluated on basis words; the empty
word is never fed to f. The expansion is exactly the sum over ordered
partitions into nonempty consecutive blocks. -/
noncomputable def expand (f : List A → Letters k B) : Words k A →ₗ[k] Words k B :=
  Finsupp.linearCombination k fun w =>
    ((cuts (FreeMonoid.toList w)).map fun p => (p.map (letter ∘ f)).prod).sum

theorem expand_word (f : List A → Letters k B) (w : List A) :
    expand f (word w) = ((cuts w).map fun p => (p.map (letter ∘ f)).prod).sum := by
  let v : FreeMonoid A → Words k B := fun x =>
    ((cuts (FreeMonoid.toList x)).map fun p => (p.map (letter ∘ f)).prod).sum
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1 : k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v := v) k 1 _).trans (one_smul _ _)

@[simp] theorem expand_empty (f : List A → Letters k B) :
    expand f (word []) = 1 := by simp [expand_word]

@[simp] theorem expand_singleton (f : List A → Letters k B) (a : A) :
    expand f (word [a]) = letter (f [a]) := by
  simp [expand_word, cuts, atoms, otherCuts, mergeFront]

/-- On each basis tensor of length m the deviation from the tensor
power of the unary component has length strictly less than m. -/
theorem expand_diagonal_error (f : List A → Letters k B) (u : Letters k A →ₗ[k] Letters k B)
    (unary : ∀ a, f [a] = u (Finsupp.single a 1)) (w : List A) :
    expand f (word w) - diagonal u (word w) ∈ Short k B w.length := by
  rw [expand_word, diagonal_word, cuts, List.map_cons, List.sum_cons]
  have atom : ((atoms w).map (letter ∘ f)).prod =
      (w.map fun a => letter (u (Finsupp.single a 1))).prod := by
    simp [atoms, List.map_map, Function.comp_def, unary]
  rw [atom, add_sub_cancel_left]
  have hs : ∀ p ∈ otherCuts w, (p.map (letter ∘ f)).prod ∈ Short k B w.length := by
    intro p hp
    exact short_mono (Nat.succ_le_of_lt (otherCuts_short hp)) (product_short f p)
  generalize otherCuts w = l at hs ⊢
  induction l with
  | nil => simp
  | cons p ps ih =>
    exact (Short k B w.length).add_mem (hs _ List.mem_cons_self)
      (ih fun q hq => hs _ (List.mem_cons_of_mem _ hq))

theorem expand_error_lowers (f : List A → Letters k B) (u : Letters k A →ₗ[k] Letters k B)
    (unary : ∀ a, f [a] = u (Finsupp.single a 1)) {n : ℕ} {x : Words k A}
    (hx : x ∈ Short k A (n + 1)) :
    expand f x - diagonal u x ∈ Short k B n := by
  change (expand f - (diagonal u).toLinearMap) x ∈ _
  apply map_mem_of_single
  intro w hw
  change expand f (word (FreeMonoid.toList w)) -
      diagonal u (word (FreeMonoid.toList w)) ∈ _
  exact short_mono (Nat.le_of_lt_succ (mem_short.mp hx w hw)) (expand_diagonal_error f u unary _)

end Taylor

section Series

variable {k A B : Type*} [Field k]

/-- The finite sum 1 + L + ... + L^(n−1), in the ring of linear
endomorphisms; its input is not an infinite product or series. -/
noncomputable def geometric (L : Module.End k (Words k A)) : ℕ → Module.End k (Words k A)
  | 0 => 0
  | n + 1 => geometric L n + L ^ n

theorem geom_left (L : Module.End k (Words k A)) (n : ℕ) :
    (1 - L) * geometric L n = 1 - L ^ n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

theorem geom_right (L : Module.End k (Words k A)) (n : ℕ) :
    geometric L n * (1 - L) = 1 - L ^ n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, add_mul, ih, mul_sub, mul_one, ← pow_succ, sub_add_sub_cancel]

theorem power_kills (L : Module.End k (Words k A))
    (lower : ∀ n (x : Words k A), x ∈ Short k A (n + 1) → L x ∈ Short k A n)
    (n : ℕ) (x : Words k A) (hx : x ∈ Short k A n) : (L ^ n) x = 0 := by
  induction n generalizing x with
  | zero => exact short_zero hx
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (lower n x hx)

theorem one_sub_bijective (L : Module.End k (Words k A))
    (lower : ∀ n (x : Words k A), x ∈ Short k A (n + 1) → L x ∈ Short k A n) :
    Function.Bijective (1 - L : Module.End k (Words k A)) := by
  constructor
  · intro x y h
    have zero : (1 - L) (x - y) = 0 := by rw [map_sub, h, sub_self]
    let n := (x - y).support.sup (fun w => (FreeMonoid.toList w).length) + 1
    have killed : (L ^ n) (x - y) = 0 := power_kills L lower n _ (every_word_sum_is_short _)
    have e : (geometric L n * (1 - L)) (x - y) = x - y := by
      rw [geom_right]
      change (x - y) - (L ^ n) (x - y) = x - y
      rw [killed, sub_zero]
    rw [Module.End.mul_apply, zero, map_zero] at e
    exact sub_eq_zero.mp e.symm
  · intro x
    let n := x.support.sup (fun w => (FreeMonoid.toList w).length) + 1
    have killed : (L ^ n) x = 0 := power_kills L lower n _ (every_word_sum_is_short _)
    refine ⟨geometric L n x, ?_⟩
    rw [← Module.End.mul_apply, geom_left]
    change x - (L ^ n) x = x
    rw [killed, sub_zero]

/-- A Taylor map whose unary component is invertible is invertible on
the full algebraic tensor-word space. Unlike an inverse asserted at
the level of H⁰, this computes an inverse of the entire bar map. -/
theorem expand_bijective (f : List A → Letters k B) (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ a, f [a] = u (Finsupp.single a 1)) : Function.Bijective (expand f) := by
  let D := diagonalIso u
  let L : Module.End k (Words k B) := 1 - (expand f).comp D.symm.toLinearMap
  have lower : ∀ n (x : Words k B), x ∈ Short k B (n + 1) → L x ∈ Short k B n := by
    intro n x hx
    have hh : D.symm x ∈ Short k A (n + 1) := diagonal_short u.symm.toLinearMap hx
    have he := expand_error_lowers f u.toLinearMap unary hh
    change expand f (D.symm x) - D (D.symm x) ∈ _ at he
    have ee : L x = -(expand f (D.symm x) - x) := by
      change x - expand f (D.symm x) = _
      exact (neg_sub _ _).symm
    rw [D.apply_symm_apply] at he
    exact ee ▸ (Short k B n).neg_mem he
  have comp : (fun x => (1 - L : Module.End k (Words k B)) (D x)) = expand f := by
    funext x
    change D x - (D x - expand f (D.symm (D x))) = expand f x
    rw [D.symm_apply_apply, sub_sub_cancel]
  rw [← comp]
  exact (one_sub_bijective L lower).comp D.bijective

noncomputable def inverseIso (f : List A → Letters k B) (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ a, f [a] = u (Finsupp.single a 1)) : Words k A ≃ₗ[k] Words k B :=
  LinearEquiv.ofBijective (expand f) (expand_bijective f u unary)

end Series


/-! ## Splitting a partition is the same as partitioning a split word. -/

section Splits

variable {A : Type*}

/-- All pairs (prefix,suffix) without duplicating or dropping either end. -/
def splits : List A → List (List A × List A)
  | [] => [([], [])]
  | a :: w => ([], a :: w) :: (splits w).map (fun (l,r) => (a :: l, r))

theorem mem_splits {w l r : List A} : (l,r) ∈ splits w ↔ l ++ r = w := by
  induction w generalizing l r with
  | nil => simp [splits, List.append_eq_nil_iff, Prod.mk.injEq]
  | cons a w ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
        rfl
      · obtain ⟨⟨x,y⟩, hx, hy⟩ := List.mem_map.mp h
        rw [← (Prod.mk.inj hy).1, ← (Prod.mk.inj hy).2, List.cons_append, ih.mp hx]
    · intro h
      cases l with
      | nil => exact List.mem_cons.mpr (Or.inl (Prod.ext rfl h))
      | cons b bs =>
        have eq : b = a ∧ bs ++ r = w := by simpa using h
        obtain ⟨rfl, eq⟩ := eq
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(bs,r), ih.mpr eq, rfl⟩)

theorem splits_nodup (w : List A) : (splits w).Nodup := by
  induction w with
  | nil => simp [splits]
  | cons a w ih =>
    rw [splits, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨⟨p,q⟩, _, hy⟩ := List.mem_map.mp h
      exact List.cons_ne_nil _ _ (Prod.mk.inj hy).1
    · exact ih.map (fun ⟨b,c⟩ ⟨d,e⟩ h => Prod.ext
        (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)

def splitBlocks (w : List A) : List (List (List A) × List (List A)) :=
  (cuts w).flatMap splits

def partitionSides (w : List A) : List (List (List A) × List (List A)) :=
  (splits w).flatMap fun (l,r) => (cuts l).flatMap fun p => (cuts r).map (fun q => (p,q))

theorem splitBlocks_nodup (w : List A) : (splitBlocks w).Nodup := by
  rw [splitBlocks, List.nodup_flatMap]
  refine ⟨fun p _ => splits_nodup p, (cuts_nodup w).imp ?_⟩
  intro p q h
  apply List.disjoint_left.mpr
  intro x hp hq
  exact h ((mem_splits.mp hp).symm.trans (mem_splits.mp hq))

private theorem partition_pair_nodup (l r : List A) :
    ((cuts l).flatMap fun p => (cuts r).map (fun q => (p,q))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => (cuts_nodup r).map (fun q q' h => (Prod.mk.inj h).2),
    (cuts_nodup l).imp ?_⟩
  intro p p' h
  apply List.disjoint_left.mpr
  intro x hp hp'
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q', _, eq⟩ := List.mem_map.mp hp'
  exact h ((Prod.mk.inj eq).1.symm)

theorem partitionSides_nodup (w : List A) : (partitionSides w).Nodup := by
  rw [partitionSides, List.nodup_flatMap]
  constructor
  · intro ⟨l,r⟩ _
    exact partition_pair_nodup l r
  · apply (splits_nodup w).imp
    intro ⟨l,r⟩ ⟨l',r'⟩ h
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p', hp', hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨q', hq', heq⟩ := List.mem_map.mp hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact h (Prod.ext ((cut_blocks hp).1.symm.trans (cut_blocks hp').1)
      ((cut_blocks hq).1.symm.trans (cut_blocks hq').1))

/-- A reindexing of the finite sum behind deconcatenation of an
A-infinity morphism on a basis word. -/
theorem split_partition_perm (w : List A) : (splitBlocks w).Perm (partitionSides w) := by
  apply (List.perm_ext_iff_of_nodup (splitBlocks_nodup w) (partitionSides_nodup w)).mpr
  intro ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp h
    have eq := mem_splits.mp hs
    subst b
    obtain ⟨he, hne⟩ := cut_blocks hb
    apply List.mem_flatMap.mpr
    refine ⟨(p.flatten, q.flatten), mem_splits.mpr (by simpa using he), ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨p, cuts_exhaustive rfl (fun a ha => hne _ (List.mem_append_left _ ha)), ?_⟩
    exact List.mem_map.mpr
      ⟨q, cuts_exhaustive rfl (fun a ha => hne _ (List.mem_append_right _ ha)), rfl⟩
  · intro h
    obtain ⟨⟨l,r⟩, hb, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨s, hh, hp⟩ := List.mem_map.mp hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    apply List.mem_flatMap.mpr
    refine ⟨t ++ s, cuts_exhaustive ?_ ?_, mem_splits.mpr rfl⟩
    · rw [List.flatten_append, (cut_blocks ht).1, (cut_blocks hh).1, mem_splits.mp hb]
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (cut_blocks ht).2 a ha
      · exact (cut_blocks hh).2 a ha

end Splits


/-! ## Deconcatenation and the coalgebra equation. -/

section Coalgebra

open scoped TensorProduct

variable {k A B : Type*} [Field k]

noncomputable def deconcat : Words k A →ₗ[k] (Words k A ⊗[k] Words k A) :=
  Finsupp.linearCombination k fun w =>
    ((splits (FreeMonoid.toList w)).map fun (l,r) => word l ⊗ₜ[k] word r).sum

theorem deconcat_word (w : List A) :
    deconcat (word w) = ((splits w).map fun (l,r) => word l ⊗ₜ[k] word r).sum := by
  let v : FreeMonoid A → Words k A ⊗[k] Words k A := fun w =>
    ((splits (FreeMonoid.toList w)).map fun (l,r) => word l ⊗ₜ[k] word r).sum
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1 : k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v := v) k 1 _).trans (one_smul _ _)

theorem deconcat_one : deconcat (1 : Words k A) = 1 ⊗ₜ[k] 1 := by
  simp [← word_nil, deconcat_word, splits]

private theorem word_linear_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Words k A →ₗ[k] M} (basis : ∀ w, f (word w) = g (word w)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  have h : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have ei : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [ei, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change f (MonoidAlgebra.single i r) = g (MonoidAlgebra.single i r)
  rw [h, map_smul, map_smul, basis]

/-- Deconcatenating a cons. The tail may be any finite linear
combination of words. -/
theorem deconcat_cons (a : A) (x : Words k A) :
    deconcat (word [a] * x) = (1 : Words k A) ⊗ₜ[k] (word [a] * x) +
      TensorProduct.map (LinearMap.mul k (Words k A) (word [a])) LinearMap.id (deconcat x) := by
  let L := LinearMap.mul k (Words k A) (word [a])
  let I := TensorProduct.mk k (Words k A) (Words k A) 1
  let V := TensorProduct.map L (LinearMap.id : Words k A →ₗ[k] Words k A)
  change (deconcat.comp L) x = (I.comp L + V.comp deconcat) x
  have applyL (y : Words k A) : L y = word [a] * y := rfl
  have eq : (deconcat (k:=k) (A:=A)).comp L = I.comp L + V.comp deconcat := by
    refine word_linear_ext (k:=k) (A:=A)
      (M:=Words k A ⊗[k] Words k A) ?_
    intro w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, applyL, I, TensorProduct.mk_apply,
      ← word_append]
    have h : [a] ++ w = a :: w := rfl
    rw [h, deconcat_word, splits, List.map_cons, List.sum_cons, deconcat_word, map_list_sum]
    simp only [word_nil]
    congr 1
    apply congrArg List.sum
    simp only [List.map_map]
    apply List.map_congr_left
    intro ⟨p,q⟩ _
    change (word (a :: p) : Words k A) ⊗ₜ[k] word q = V (word p ⊗ₜ[k] word q)
    simp only [V, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [applyL, ← word_append]
    rfl
  exact congrArg (fun f : Words k A →ₗ[k] Words k A ⊗[k] Words k A => f x) eq

/-- Same cons formula with an arbitrary linear combination of letters
on the left. -/
theorem deconcat_letter_mul (v : Letters k A) (x : Words k A) :
    deconcat (letter v * x) = (1 : Words k A) ⊗ₜ[k] (letter v * x) +
      TensorProduct.map (LinearMap.mul k (Words k A) (letter v)) LinearMap.id (deconcat x) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [TensorProduct.map_zero_left]
  | add v w hv hw =>
    rw [map_add, add_mul, map_add, hv, hw, TensorProduct.tmul_add,
      map_add, TensorProduct.map_add_left, LinearMap.add_apply]
    abel
  | single a r =>
    rw [letter_single, smul_mul_assoc, map_smul, deconcat_cons, smul_add,
      TensorProduct.tmul_smul, map_smul, TensorProduct.map_smul_left, LinearMap.smul_apply]

private theorem sum_map_flatMap {I J V : Type*} [AddMonoid V]
    (l : List I) (f : I → List J) (v : J → V) :
    ((l.flatMap f).map v).sum = (l.map fun i => ((f i).map v).sum).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem sum_tmul_list (l : List (Words k A)) (x : Words k A) :
    l.sum ⊗ₜ[k] x = (l.map fun v => v ⊗ₜ[k] x).sum := by
  simpa only [LinearMap.flip_apply, TensorProduct.mk_apply] using
    map_list_sum ((TensorProduct.mk k (Words k A) (Words k A)).flip x) l

private theorem tmul_sum_list (l : List (Words k A)) (x : Words k A) :
    x ⊗ₜ[k] l.sum = (l.map fun v => x ⊗ₜ[k] v).sum := by
  simpa only [TensorProduct.mk_apply] using
    map_list_sum (TensorProduct.mk k (Words k A) (Words k A) x) l

theorem deconcat_product (f : A → Letters k B) (w : List A) :
    deconcat ((w.map (letter ∘ f)).prod) =
      ((splits w).map fun (l,r) => (l.map (letter ∘ f)).prod ⊗ₜ[k] (r.map (letter ∘ f)).prod).sum := by
  induction w with
  | nil => simp [splits, deconcat_one]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    rw [deconcat_letter_mul, ih, splits, List.map_cons, List.sum_cons, List.map_nil,
      List.prod_nil, List.map_cons, List.prod_cons, Function.comp_apply, map_list_sum]
    congr 1
    apply congrArg List.sum
    simp only [List.map_map]
    apply List.map_congr_left
    intro ⟨p,q⟩ _
    rw [Function.comp_apply, TensorProduct.map_tmul]
    rfl

private theorem expand_is_coalgebra_word (f : List A → Letters k B) (w : List A) :
    deconcat (expand f (word w)) =
      TensorProduct.map (expand f) (expand f) (deconcat (word w)) := by
  let T := fun p : List (List A) × List (List A) =>
    (p.1.map (letter ∘ f)).prod ⊗ₜ[k] (p.2.map (letter ∘ f)).prod
  calc
    _ = ((splitBlocks w).map T).sum := by
      rw [expand_word, map_list_sum, List.map_map, splitBlocks, sum_map_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      exact deconcat_product f p
    _ = ((partitionSides w).map T).sum := ((split_partition_perm w).map T).sum_eq
    _ = _ := by
      rw [deconcat_word, map_list_sum, List.map_map, partitionSides, sum_map_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨l,r⟩ _
      rw [Function.comp_apply, TensorProduct.map_tmul, expand_word, expand_word,
        sum_tmul_list, List.map_map, sum_map_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      rw [Function.comp_apply, tmul_sum_list]
      simp only [List.map_map, T]
      rfl

/-- The map assembled from the Taylor coefficients satisfies the
coalgebra equation for deconcatenation; it is not a supplied axiom. -/
theorem expand_is_coalgebra (f : List A → Letters k B) :
    deconcat.comp (expand f) = (TensorProduct.map (expand f) (expand f)).comp deconcat :=
  word_linear_ext (expand_is_coalgebra_word f)

end Coalgebra


/-! ## The inverse preserves the coalgebra and bar differential. -/

section Inverse

open scoped TensorProduct

variable {k A B : Type*} [Field k]
  (f : List A → Letters k B) (u : Letters k A ≃ₗ[k] Letters k B)
  (unary : ∀ a, f [a] = u (Finsupp.single a 1))

@[simp] theorem inverseIso_apply (x : Words k A) : inverseIso f u unary x = expand f x := rfl

include unary in
theorem expand_letters (x : Letters k A) :
    expand f (letter x) = letter (u x) := by
  have h : (expand f).comp letter = letter.comp u.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply, letter_single, map_smul, expand_singleton, unary]
    have hr : r • (Finsupp.single a (1 : k)) = Finsupp.single a r := by
      rw [Finsupp.smul_single', mul_one]
    calc
      r • letter (u (Finsupp.single a 1)) = letter (r • u (Finsupp.single a 1)) :=
        (letter.map_smul r _).symm
      _ = letter (u (r • Finsupp.single a 1)) := congrArg letter (u.map_smul r _).symm
      _ = _ := congrArg (fun z => letter (u z)) hr
  exact congrArg (fun q : Letters k A →ₗ[k] Words k B => q x) h

theorem inverse_letters (y : Letters k B) :
    (inverseIso f u unary).symm (letter y) = letter (u.symm y) := by
  apply (inverseIso f u unary).injective
  rw [LinearEquiv.apply_symm_apply, inverseIso_apply, expand_letters f u unary, u.apply_symm_apply]

theorem inverse_coaugmentation :
    (inverseIso f u unary).symm (1 : Words k B) = 1 := by
  apply (inverseIso f u unary).injective
  rw [LinearEquiv.apply_symm_apply, inverseIso_apply]
  exact (expand_empty f).symm

theorem inverse_is_coalgebra (y : Words k B) :
    deconcat ((inverseIso f u unary).symm y) =
      TensorProduct.map (inverseIso f u unary).symm.toLinearMap
        (inverseIso f u unary).symm.toLinearMap (deconcat y) := by
  let e := inverseIso f u unary
  let E := TensorProduct.congr e e
  have h : E (deconcat (e.symm y)) = deconcat y := by
    have h₁ := congrArg (fun ψ : Words k A →ₗ[k] Words k B ⊗[k] Words k B =>
        ψ (e.symm y)) (expand_is_coalgebra f)
    change deconcat (e (e.symm y)) = E (deconcat (e.symm y)) at h₁
    rw [e.apply_symm_apply] at h₁
    exact h₁.symm
  exact (E.symm_apply_apply _).symm.trans (congrArg E.symm h)

/-- No separate assumption that the inverse commutes with b is needed.
This is the actual bar linear map with the prescribed Taylor expression. -/
theorem inverse_commutes (b : Words k A →ₗ[k] Words k A)
    (b' : Words k B →ₗ[k] Words k B)
    (chain : b'.comp (expand f) = (expand f).comp b) (y : Words k B) :
    b ((inverseIso f u unary).symm y) = (inverseIso f u unary).symm (b' y) := by
  let e := inverseIso f u unary
  have h := congrArg (fun q : Words k A →ₗ[k] Words k B => q (e.symm y)) chain
  change b' (e (e.symm y)) = e (b (e.symm y)) at h
  rw [e.apply_symm_apply] at h
  apply e.injective
  rw [e.apply_symm_apply]
  exact h.symm

/-- If the forward Taylor coefficients restrict to the specified
lower isomorphism, then the constructed inverse restricts to its
inverse. The quotient maps are allowed to have nonzero kernel. -/
theorem inverse_truncates {A₀ B₀ : Type*}
    (p : Words k A →ₗ[k] Words k A₀) (q : Words k B →ₗ[k] Words k B₀)
    (specified : Words k A₀ ≃ₗ[k] Words k B₀)
    (keeps : q.comp (expand f) = specified.toLinearMap.comp p) (y : Words k B) :
    p ((inverseIso f u unary).symm y) = specified.symm (q y) := by
  let e := inverseIso f u unary
  have h := congrArg (fun Q : Words k A →ₗ[k] Words k B₀ => Q (e.symm y)) keeps
  change q (e (e.symm y)) = specified (p (e.symm y)) at h
  rw [e.apply_symm_apply] at h
  apply specified.injective
  rw [specified.apply_symm_apply]
  exact h.symm

/-- The counit, evaluated via the monoid augmentation sending a
generator to zero rather than sending it to one. -/
noncomputable def counit (k A : Type*) [Field k] : Words k A →ₐ[k] k :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun _ : A => 0)

theorem counit_word (w : List A) :
    counit k A (word w) = match w with | [] => 1 | _ :: _ => 0 := by
  rw [counit, word, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_apply]
  cases w <;> simp

@[simp] theorem counit_letter (v : Letters k A) : counit k A (letter v) = 0 := by
  have h : (counit k A).toLinearMap.comp letter = 0 := by
    apply Finsupp.lhom_ext
    intro a r
    simp [LinearMap.comp_apply, counit_word]
  exact congrArg (fun q : Letters k A →ₗ[k] k => q v) h

private theorem counit_product_blocks (p : List (List A)) (hp : p ≠ []) :
    counit k B ((p.map (letter ∘ f)).prod) = 0 := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons q qs => simp

theorem expand_preserves_counit :
    (counit k B).toLinearMap.comp (expand f) = (counit k A).toLinearMap := by
  apply word_linear_ext
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  by_cases h : w = []
  · subst w
    simp [counit_word]
  have hw : counit k A (word w) = 0 := by
    rw [counit_word]
    cases w with
    | nil => exact (h rfl).elim
    | cons a w => rfl
  rw [expand_word, hw, map_list_sum, List.map_map]
  have hz : ∀ p ∈ cuts w, counit k B ((p.map (letter ∘ f)).prod) = 0 := by
    intro p hp
    have he := (cut_blocks hp).1
    exact counit_product_blocks f p (fun hn => h (by simpa [hn] using he.symm))
  generalize cuts w = l at hz ⊢
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    rw [hz _ List.mem_cons_self, ih (fun q hq => hz _ (List.mem_cons_of_mem _ hq)), add_zero]

theorem inverse_preserves_counit (y : Words k B) :
    counit k A ((inverseIso f u unary).symm y) = counit k B y := by
  let e := inverseIso f u unary
  have h := congrArg (fun q : Words k A →ₗ[k] k => q (e.symm y))
    (expand_preserves_counit f)
  change counit k B (e (e.symm y)) = counit k A (e.symm y) at h
  rw [e.apply_symm_apply] at h
  exact h.symm

end Inverse


/-! ## Weight preservation is independent of the length filtration. -/

section Grading

variable {k A B : Type*} [Field k]

def degree (g : A → ℤ) (w : List A) : ℤ := (w.map g).sum

@[simp] theorem degree_append (g : A → ℤ) (a b : List A) :
    degree g (a ++ b) = degree g a + degree g b := by simp [degree, List.sum_append]

def Homogeneous (k : Type*) [Field k] (g : A → ℤ) (j : ℤ) : Submodule k (Words k A) :=
  Finsupp.supported k k {w | degree g (FreeMonoid.toList w) = j}

theorem word_grade (g : A → ℤ) (w : List A) : word (k := k) w ∈ Homogeneous k g (degree g w) := by
  refine (Finsupp.mem_supported k _).mpr fun x hx => ?_
  have h : x = FreeMonoid.ofList w := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (a:=FreeMonoid.ofList w) (b:=(1:k)) hx)
  subst x
  rfl

theorem grade_mul {g : A → ℤ} {i j : ℤ} {x y : Words k A}
    (hx : x ∈ Homogeneous k g i) (hy : y ∈ Homogeneous k g j) :
    x * y ∈ Homogeneous k g (i + j) := by
  classical
  apply (Finsupp.mem_supported' k _).mpr
  intro w hw
  change degree g (FreeMonoid.toList w) ≠ i + j at hw
  rw [MonoidAlgebra.mul_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro b hb
  have h : a * b ≠ w := by
    intro eq
    apply hw
    rw [← eq, FreeMonoid.toList_mul, degree_append]
    exact congrArg₂ (· + ·) ((Finsupp.mem_supported k x).mp hx ha)
      ((Finsupp.mem_supported k y).mp hy hb)
  simp [h]

theorem letter_grade {g : A → ℤ} {i : ℤ} {x : Letters k A}
    (hx : ∀ w ∈ x.support, g w = i) : letter x ∈ Homogeneous k g i := by
  apply combination_mem
  intro a ha
  rw [← hx a ha]
  simpa [degree] using (word_grade (k:=k) g [a])

theorem block_product_grade (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fdeg : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (p : List (List A)) (hn : ∀ w ∈ p, w ≠ []) :
    (p.map (letter ∘ f)).prod ∈ Homogeneous k h (degree g p.flatten) := by
  induction p with
  | nil => simpa only [List.flatten_nil, List.map_nil, List.prod_nil, word_nil, degree] using
      (word_grade (k:=k) h [])
  | cons w p ih =>
    rw [List.flatten_cons, degree_append, List.map_cons, List.prod_cons]
    exact grade_mul (letter_grade (fdeg w (hn w List.mem_cons_self)))
      (ih fun v hv => hn v (List.mem_cons_of_mem _ hv))

theorem expand_word_grade (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fdeg : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (w : List A) : expand f (word w) ∈ Homogeneous k h (degree g w) := by
  rw [expand_word]
  have hh : ∀ p ∈ cuts w, (p.map (letter ∘ f)).prod ∈ Homogeneous k h (degree g w) := by
    intro p hp
    obtain ⟨hw, hn⟩ := cut_blocks hp
    rw [← hw]
    exact block_product_grade f g h fdeg p hn
  generalize cuts w = l at hh ⊢
  induction l with
  | nil => simp
  | cons p ps ih =>
    exact (Homogeneous k h (degree g w)).add_mem (hh _ List.mem_cons_self)
      (ih fun q hq => hh _ (List.mem_cons_of_mem _ hq))

noncomputable def project (g : A → ℤ) (j : ℤ) : Words k A →ₗ[k] Words k A where
  toFun x := x.filter (fun w => degree g (FreeMonoid.toList w) = j)
  map_add' _ _ := Finsupp.filter_add
  map_smul' c x := by
    apply Finsupp.ext
    intro w
    let p := fun w => degree g (FreeMonoid.toList w) = j
    change (Finsupp.filter p (c • x)) w = (c • (Finsupp.filter p x) : FreeMonoid A →₀ k) w
    simp only [Finsupp.filter_apply, Finsupp.smul_apply, p]
    split <;> simp

theorem project_grade {g : A → ℤ} {i : ℤ} (j : ℤ) {x : Words k A}
    (hx : x ∈ Homogeneous k g i) :
    project g j x = if i = j then x else 0 := by
  apply Finsupp.ext
  intro w
  change (Finsupp.filter _ x) w = (if i = j then x else 0) w
  rw [Finsupp.filter_apply]
  by_cases hw : w ∈ x.support
  · have h : degree g (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp hx hw
    rw [h]
    split <;> rfl
  · have e : x w = 0 := by simpa [Finsupp.mem_support_iff] using hw
    split <;> split <;> simp [e]

theorem expand_commutes_project (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fdeg : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w) (j : ℤ) :
    (project h j).comp (expand f) = (expand f).comp (project g j) := by
  apply word_linear_ext
  intro w
  simp only [LinearMap.comp_apply, project_grade j (word_grade (k:=k) g w),
    project_grade j (expand_word_grade f g h fdeg w)]
  split <;> simp

theorem inverse_commutes_project (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (fdeg : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ a, f [a] = u (Finsupp.single a 1)) (j : ℤ) (y : Words k B) :
    project g j ((inverseIso f u unary).symm y) =
      (inverseIso f u unary).symm (project h j y) :=
  inverse_commutes f u unary (project g j) (project h j)
    (expand_commutes_project f g h fdeg j) y

end Grading


/-! ## No higher inverse coefficient on a word containing the unit. -/

section Units

variable {k A B : Type*} [Field k]

/-- Evaluating on basis words, normalization means that higher
coefficients vanish whenever the distinguished (homogeneous) unit
letter occurs. No condition is imposed on a word that lacks it. -/
def Normalized (a : A) (f : List A → Letters k B) : Prop :=
  ∀ w, a ∈ w → 2 ≤ w.length → f w = 0

def Supported (k : Type*) [Field k] (P : List A → Prop) : Submodule k (Words k A) :=
  Finsupp.supported k k {w | P (FreeMonoid.toList w)}

abbrev Degenerate (k : Type*) [Field k] (a : A) : Submodule k (Words k A) :=
  Supported k (fun w => a ∈ w ∧ 2 ≤ w.length)

theorem supported_word {P : List A → Prop} {w : List A} (h : P w) :
    word (k:=k) w ∈ Supported k P := by
  apply (Finsupp.mem_supported k _).mpr
  intro x hx
  have he : x = FreeMonoid.ofList w := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (a:=FreeMonoid.ofList w) (b:=(1:k)) hx)
  subst x
  exact h

theorem supported_mul {P Q R : List A → Prop} {x y : Words k A}
    (hx : x ∈ Supported k P) (hy : y ∈ Supported k Q)
    (append : ∀ a b, P a → Q b → R (a ++ b)) : x * y ∈ Supported k R := by
  classical
  apply (Finsupp.mem_supported' k _).mpr
  intro w hw
  change ¬ R (FreeMonoid.toList w) at hw
  rw [MonoidAlgebra.mul_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro b hb
  have h : a * b ≠ w := by
    intro eq
    apply hw
    rw [← eq, FreeMonoid.toList_mul]
    exact append _ _ ((Finsupp.mem_supported k x).mp hx ha)
      ((Finsupp.mem_supported k y).mp hy hb)
  simp [h]

theorem supported_inter {P Q : List A → Prop} {x : Words k A}
    (hp : x ∈ Supported k P) (hq : x ∈ Supported k Q) :
    x ∈ Supported k (fun w => P w ∧ Q w) :=
  (Finsupp.mem_supported k x).mpr fun _ hx =>
    ⟨(Finsupp.mem_supported k x).mp hp hx, (Finsupp.mem_supported k x).mp hq hx⟩

theorem supported_imp {P Q : List A → Prop} {x : Words k A}
    (hx : x ∈ Supported k P) (imp : ∀ w, P w → Q w) : x ∈ Supported k Q :=
  (Finsupp.mem_supported k x).mpr fun _ hw => imp _ ((Finsupp.mem_supported k x).mp hx hw)

theorem supported_any (x : Words k A) : x ∈ Supported k (fun _ => True) :=
  (Finsupp.mem_supported k x).mpr fun _ _ => trivial

theorem product_contains_marker {I : Type*} (f : I → Letters k A) (p : List I) (a : A)
    (mark : ∃ i ∈ p, f i = Finsupp.single a 1) :
    (p.map (letter ∘ f)).prod ∈ Supported k (fun w => a ∈ w) := by
  induction p with
  | nil => simp at mark
  | cons j p ih =>
    obtain ⟨i, hi, hv⟩ := mark
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    rcases List.mem_cons.mp hi with rfl | hi
    · have h : letter (f i) ∈ Supported k (fun w => a ∈ w) := by
        rw [hv, letter_single, one_smul]
        exact supported_word (by simp)
      exact supported_mul h (supported_any _) (fun _ _ h _ => List.mem_append_left _ h)
    · exact supported_mul (supported_any _) (ih ⟨i, hi, hv⟩)
        (fun _ _ _ h => List.mem_append_right _ h)

theorem product_length {I : Type*} (f : I → Letters k A) (p : List I) :
    (p.map (letter ∘ f)).prod ∈ Supported k (fun w => w.length = p.length) := by
  induction p with
  | nil => simpa only [List.map_nil, List.prod_nil, word_nil, List.length_nil] using
      (supported_word (k:=k) (P:=fun w : List A => w.length = 0) (w:=[]) rfl)
  | cons i p ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    have hs : letter (f i) ∈ Supported k (fun w => w.length = 1) := by
      apply combination_mem
      intro a _
      exact supported_word rfl
    exact supported_mul hs ih (fun a b ha hb => by simp [List.length_append, ha, hb, Nat.add_comm])

private theorem marker_and_length {I : Type*} (f : I → Letters k A) (p : List I) (a : A)
    (mark : ∃ i ∈ p, f i = Finsupp.single a 1) (len : 2 ≤ p.length) :
    (p.map (letter ∘ f)).prod ∈ Degenerate k a :=
  supported_inter (product_contains_marker f p a mark)
    (supported_imp (product_length f p) (fun _ hw => hw.symm ▸ len))

theorem diagonal_preserves_degenerate (f : Letters k A →ₗ[k] Letters k B)
    {a : A} {b : B} (unit : f (Finsupp.single a 1) = Finsupp.single b 1) {x : Words k A}
    (hx : x ∈ Degenerate k a) : diagonal f x ∈ Degenerate k b := by
  apply map_mem_of_single (diagonal f).toLinearMap x
  intro i hi
  have hh : a ∈ FreeMonoid.toList i ∧ 2 ≤ (FreeMonoid.toList i).length :=
    (Finsupp.mem_supported k x).mp hx hi
  change diagonal f (word (FreeMonoid.toList i)) ∈ _
  rw [diagonal_word]
  exact marker_and_length (fun j => f (Finsupp.single j 1)) _ b ⟨a, hh.1, unit⟩ hh.2

theorem expand_preserves_degenerate (f : List A → Letters k B)
    {a : A} {b : B} (norm : Normalized a f) (unit : f [a] = Finsupp.single b 1)
    {x : Words k A} (hx : x ∈ Degenerate k a) : expand f x ∈ Degenerate k b := by
  apply map_mem_of_single (expand f) x
  intro i hi
  let w := FreeMonoid.toList i
  have hh : a ∈ w ∧ 2 ≤ w.length := (Finsupp.mem_supported k x).mp hx hi
  change expand f (word w) ∈ _
  rw [expand_word]
  have all : ∀ p ∈ cuts w, (p.map (letter ∘ f)).prod ∈ Degenerate k b := by
    intro p hp
    obtain ⟨flat, nonempty⟩ := cut_blocks hp
    obtain ⟨q, hq, hu⟩ := List.mem_flatten.mp (flat.symm ▸ hh.1)
    by_cases big : 2 ≤ q.length
    · have z : (p.map (letter ∘ f)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, by simp [norm q hu big]⟩)
      rw [z]
      exact (Degenerate k b).zero_mem
    · have one : q.length = 1 := by
        have nonzero : q.length ≠ 0 := fun h => nonempty q hq (List.eq_nil_of_length_eq_zero h)
        omega
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp one
      have he : a = c := List.mem_singleton.mp hu
      subst c
      have pbig : 2 ≤ p.length := by
        by_contra small
        have nz : p.length ≠ 0 := fun h => by simp [List.eq_nil_of_length_eq_zero h] at hq
        have ps : p.length = 1 := by omega
        obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp ps
        have qeq := List.mem_singleton.mp hq
        subst q
        have hw : w = [a] := by simpa using flat.symm
        have contra := hh.2
        simp [hw] at contra
      exact marker_and_length f p b ⟨[a], hq, unit⟩ pbig
  generalize cuts w = l at all ⊢
  induction l with
  | nil => simp
  | cons p ps ih =>
    exact (Degenerate k b).add_mem (all _ List.mem_cons_self)
      (ih fun q hq => all _ (List.mem_cons_of_mem _ hq))


/-- An invariant subspace of the length-lowering error is invariant
under the *finite* geometric sums as well. -/
theorem geom_invariant (L : Module.End k (Words k A)) (V : Submodule k (Words k A))
    (preserve : ∀ x ∈ V, L x ∈ V) (n : ℕ) {x : Words k A} (hx : x ∈ V) :
    geometric L n x ∈ V := by
  have pow : ∀ n (y : Words k A), y ∈ V → (L ^ n) y ∈ V := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (preserve y hy)
  induction n with
  | zero => simp [geometric]
  | succ n ih => exact V.add_mem ih (pow n x hx)

theorem inverse_preserves_degenerate (f : List A → Letters k B)
    (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ j, f [j] = u (Finsupp.single j 1))
    {a : A} {b : B} (norm : Normalized a f) (unit : f [a] = Finsupp.single b 1)
    {y : Words k B} (hy : y ∈ Degenerate k b) :
    (inverseIso f u unary).symm y ∈ Degenerate k a := by
  let D := diagonalIso u
  let L : Module.End k (Words k B) := 1 - (expand f).comp D.symm.toLinearMap
  have inverseUnit : u.symm (Finsupp.single b 1) = Finsupp.single a 1 := by
    apply u.injective
    rw [u.apply_symm_apply, ← unary, unit]
  have preserveD (x : Words k B) (hx : x ∈ Degenerate k b) : D.symm x ∈ Degenerate k a :=
    diagonal_preserves_degenerate u.symm.toLinearMap inverseUnit hx
  have preserveL (x : Words k B) (hx : x ∈ Degenerate k b) : L x ∈ Degenerate k b := by
    change x - expand f (D.symm x) ∈ Degenerate k b
    exact (Degenerate k b).sub_mem hx (expand_preserves_degenerate f norm unit (preserveD x hx))
  have lower (n : ℕ) (x : Words k B) (hx : x ∈ Short k B (n + 1)) : L x ∈ Short k B n := by
    have hh : D.symm x ∈ Short k A (n + 1) := diagonal_short u.symm.toLinearMap hx
    have he := expand_error_lowers f u.toLinearMap unary hh
    change expand f (D.symm x) - D (D.symm x) ∈ _ at he
    rw [D.apply_symm_apply] at he
    change x - expand f (D.symm x) ∈ _
    rw [← neg_sub]
    exact (Short k B n).neg_mem he
  let n := y.support.sup (fun w => (FreeMonoid.toList w).length) + 1
  let v := geometric L n y
  have hv : v ∈ Degenerate k b := geom_invariant L _ preserveL n hy
  have hkill : (L ^ n) y = 0 := power_kills L lower n y (every_word_sum_is_short y)
  have hseries : (1 - L : Module.End k (Words k B)) v = y := by
    change ((1 - L) * geometric L n) y = y
    rw [geom_left]
    change y - (L ^ n) y = y
    rw [hkill, sub_zero]
  have eq : (inverseIso f u unary).symm y = D.symm v := by
    apply (inverseIso f u unary).injective
    rw [LinearEquiv.apply_symm_apply, inverseIso_apply]
    change v - (v - expand f (D.symm v)) = y at hseries
    rw [sub_sub_cancel] at hseries
    exact hseries.symm
  rw [eq]
  exact preserveD v hv

theorem inverse_unit (f : List A → Letters k B)
    (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ j, f [j] = u (Finsupp.single j 1))
    {a : A} {b : B} (unit : f [a] = Finsupp.single b 1) :
    (inverseIso f u unary).symm (word [b]) = word [a] := by
  apply (inverseIso f u unary).injective
  rw [LinearEquiv.apply_symm_apply, inverseIso_apply, expand_singleton, unit,
    letter_single, one_smul]

private theorem degenerate_project_zero {a : A} {x : Words k A} (hx : x ∈ Degenerate k a) :
    project (fun _ => 1) 1 x = 0 := by
  apply Finsupp.ext
  intro w
  change (Finsupp.filter _ x) w = 0
  rw [Finsupp.filter_apply]
  split
  next hd =>
    by_contra nonzero
    have hh : a ∈ FreeMonoid.toList w ∧ 2 ≤ (FreeMonoid.toList w).length :=
      (Finsupp.mem_supported k x).mp hx (Finsupp.mem_support_iff.mpr nonzero)
    have he (v : List A) : degree (fun _ => 1) v = (v.length : ℤ) := by
      induction v with
      | nil => rfl
      | cons a v ih => simp [degree] at ih ⊢; omega
    rw [he] at hd
    omega
  next _ => rfl

/-- The projection to singleton words is the collection of unary
coefficients of a map to cogenerators (one per input word). Thus the
inverse preserves the strict unit and has no higher Taylor output
on any pure input tensor containing it. -/
theorem inverse_normalized (f : List A → Letters k B)
    (u : Letters k A ≃ₗ[k] Letters k B)
    (unary : ∀ j, f [j] = u (Finsupp.single j 1))
    {a : A} {b : B} (norm : Normalized a f) (unit : f [a] = Finsupp.single b 1)
    {w : List B} (contains : b ∈ w) (higher : 2 ≤ w.length) :
    project (fun _ => 1) 1 ((inverseIso f u unary).symm (word w)) = 0 :=
  degenerate_project_zero
    (inverse_preserves_degenerate f u unary norm unit (supported_word ⟨contains, higher⟩))

end Units


/-! ## Nontrivial control: the inverse really uses the binary coefficient. -/

section Control

variable {k : Type*} [Field k]

/-- The true letter is the formal unit. A false–false pair has one
binary Taylor coefficient, and all higher coefficients are zero. -/
noncomputable def fixture (c : k) : List Bool → Letters k Bool
  | [a] => Finsupp.single a 1
  | [false,false] => Finsupp.single false c
  | _ => 0

theorem fixture_unary (c : k) (a : Bool) :
    fixture c [a] = (LinearEquiv.refl k (Letters k Bool)) (Finsupp.single a 1) := by
  cases a <;> rfl

theorem fixture_forward (c : k) :
    expand (fixture c) (word [false,false]) = word [false,false] + c • word [false] := by
  rw [expand_word]
  simp [cuts, atoms, otherCuts, mergeFront, fixture, ← word_append]

theorem fixture_inverse (c : k) :
    (inverseIso (fixture c) (LinearEquiv.refl k (Letters k Bool)) (fixture_unary c)).symm
        (word [false,false]) = word [false,false] - c • word [false] := by
  let E := inverseIso (fixture c) (LinearEquiv.refl k (Letters k Bool)) (fixture_unary c)
  apply E.injective
  rw [E.apply_symm_apply, map_sub, map_smul]
  simp only [E, inverseIso_apply, fixture_forward, expand_singleton, fixture, letter_single,
    one_smul, add_sub_cancel_right]

theorem fixture_inverse_not_identity (c : k) (hc : c ≠ 0) :
    (inverseIso (fixture c) (LinearEquiv.refl k (Letters k Bool)) (fixture_unary c)).symm
        (word [false,false]) ≠ word [false,false] := by
  intro h
  rw [fixture_inverse] at h
  have z : c • (word [false] : Words k Bool) = 0 := by
    have h₁ : (word [false,false] : Words k Bool) - c • word [false] =
        word [false,false] - 0 := by simpa only [sub_zero] using h
    exact sub_right_inj.mp h₁
  have c0 := congrArg (fun d : Words k Bool => d (FreeMonoid.ofList [false])) z
  change (c • (Finsupp.single (FreeMonoid.ofList [false]) 1 : FreeMonoid Bool →₀ k))
      (FreeMonoid.ofList [false]) = 0 at c0
  exact hc (by simpa [Finsupp.smul_apply, smul_eq_mul] using c0)

end Control

#print axioms cuts_exhaustive
#print axioms cuts_nodup
#print axioms diagonalIso
#print axioms expand_diagonal_error
#print axioms expand_bijective
#print axioms split_partition_perm
#print axioms expand_is_coalgebra
#print axioms inverse_is_coalgebra
#print axioms inverse_preserves_counit
#print axioms inverse_commutes
#print axioms inverse_letters
#print axioms inverse_truncates
#print axioms inverse_commutes_project
#print axioms inverse_coaugmentation
#print axioms inverse_unit
#print axioms inverse_normalized
#print axioms fixture_inverse_not_identity

end HigherReconstruction.BarTriangular


import HigherReconstruction.BarTriangular

/-!
# Corestriction detects the bar defect

Lemma 4.5 uses the fact that a relative coderivation into the cofree
tensor coalgebra is determined by its projection onto cogenerators.
We prove detection using coefficients of real tensor words, without
an assumed cofree coalgebra universal property.

Conventions: include the empty word. The suspended internal degrees
are integers, independent of tensor length. For an odd coderivation
the sign in the second summand of its deconcatenation equation acts
on the left factor. No choice of desuspension conventions for the
absolute Hochschild complex is made in this module.
-/

namespace HigherReconstruction.BarCoderivation

open HigherReconstruction.BarTriangular
open scoped TensorProduct

section Coefficients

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

/-- Coefficient of a basis word; not an arbitrary observation map. -/
noncomputable def coeff (w : List A) : Words k A →ₗ[k] k :=
  Finsupp.lapply (FreeMonoid.ofList w)

@[simp] theorem coeff_eval (w : List A) (x : Words k A) :
    coeff w x = x (FreeMonoid.ofList w) := rfl

theorem coeff_word (p w : List A) [DecidableEq A] :
    coeff (k:=k) p (word w) = if p = w then 1 else 0 := by
  letI := Classical.decEq (FreeMonoid A)
  rw [coeff_eval, word, MonoidAlgebra.single, Finsupp.single_apply]
  by_cases h : p = w <;> simp_all only [Equiv.apply_eq_iff_eq, eq_comm, if_true, if_false]

/-- Evaluate a coefficient in the actual tensor product using the
universal tensor map and the scalar left unitor. -/
noncomputable def pairCoeff (p q : List A) : (Words k A ⊗[k] Words k A) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (coeff p) (coeff q))

theorem pairCoeff_tmul (p q : List A) (x y : Words k A) :
    pairCoeff p q (x ⊗ₜ[k] y) = coeff p x * coeff q y := by
  simp only [pairCoeff, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul]

private theorem sum_indicator {I : Type*} [DecidableEq I] (x : I)
    (l : List I) (nodup : l.Nodup) :
    (l.map fun y => if x = y then (1:k) else 0).sum = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons, ih h₂, List.mem_cons]
    by_cases e : x = u
    · subst u
      simp [h₁]
    · simp [e]

theorem pairCoeff_deconcat_word (p q w : List A) :
    pairCoeff (k:=k) p q (deconcat (word w)) = coeff (p ++ q) (word w) := by
  classical
  rw [deconcat_word, map_list_sum, List.map_map, coeff_word]
  calc
    _ = ((splits w).map fun x => if (p,q) = x then (1:k) else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨l,r⟩ _
      simp only [Function.comp_apply, pairCoeff_tmul, coeff_word, Prod.mk.injEq]
      split <;> split <;> simp_all
    _ = if (p,q) ∈ splits w then 1 else 0 := by
      by_cases h : (p,q) ∈ splits w <;>
        simpa [h] using (sum_indicator (k:=k) (p,q) _ (splits_nodup w))
    _ = _ := by simp only [mem_splits]

/-- A coefficient of the left-right split is precisely the coefficient
of the concatenated word, including an empty side. -/
theorem pairCoeff_deconcat (p q : List A) (x : Words k A) :
    pairCoeff p q (deconcat x) = coeff (p ++ q) x := by
  have h : (pairCoeff (k:=k) p q).comp deconcat = coeff (p ++ q) :=
    word_ext (pairCoeff_deconcat_word p q)
  exact congrArg (fun f : Words k A →ₗ[k] k => f x) h

/-- Project onto the actual cogenerator subspace, in singleton-word
coordinates. Not the projection onto internal degree one. -/
noncomputable def corestrict : Words k A →ₗ[k] Letters k A :=
  Finsupp.linearCombination k fun w =>
    match FreeMonoid.toList w with | [a] => Finsupp.single a 1 | _ => 0

theorem corestrict_word (w : List A) :
    corestrict (word (k:=k) w) = match w with | [a] => Finsupp.single a 1 | _ => 0 := by
  let v : FreeMonoid A → Letters k A :=
    fun w => match FreeMonoid.toList w with | [a] => Finsupp.single a 1 | _ => 0
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)

theorem corestrict_coeff (a : A) (x : Words k A) :
    corestrict x a = coeff [a] x := by
  classical
  have h : (Finsupp.lapply a : Letters k A →ₗ[k] k).comp corestrict = coeff [a] := by
    apply word_ext
    intro w
    rw [LinearMap.comp_apply, Finsupp.lapply_apply, corestrict_word, coeff_word]
    cases w with
    | nil => simp
    | cons b bs =>
      cases bs <;> simp [Finsupp.single_apply, eq_comm]
  exact congrArg (fun f : Words k A →ₗ[k] k => f x) h

/-- A primitive element with zero length-one part is zero. Both the
constant and every length ≥ 2 coefficient are ruled out, in every
characteristic. -/
theorem primitive_detected (x : Words k A)
    (primitive : deconcat x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x)
    (vanishes : corestrict x = 0) : x = 0 := by
  classical
  have compare (p q : List A) :
      coeff (p ++ q) x = coeff p x * coeff q 1 + coeff p 1 * coeff q x := by
    rw [← pairCoeff_deconcat, primitive, map_add, pairCoeff_tmul, pairCoeff_tmul]
  have every (w : List A) : coeff w x = 0 := by
    cases w with
    | nil =>
      have h := compare [] []
      simp only [List.nil_append, ← word_nil, coeff_word, if_true, mul_one, one_mul] at h
      have e : coeff [] x + 0 = coeff [] x + coeff [] x := by simpa only [add_zero] using h
      exact add_left_cancel e.symm
    | cons a t =>
      cases t with
      | nil =>
        rw [← corestrict_coeff, vanishes, Finsupp.zero_apply]
      | cons b t =>
        have h := compare [a] (b :: t)
        have e₁ : coeff [a] (1 : Words k A) = 0 := by
          simpa only [word_nil, List.cons_ne_nil, if_false] using
            (coeff_word (k:=k) [a] [])
        have e₂ : coeff (b :: t) (1 : Words k A) = 0 := by
          simpa only [word_nil, List.cons_ne_nil, if_false] using
            (coeff_word (k:=k) (b :: t) [])
        rw [e₁,e₂,mul_zero,zero_mul,add_zero] at h
        exact h
  apply Finsupp.ext
  intro w
  exact every (FreeMonoid.toList w)

end Coefficients


/-! ## Proper cuts and detection by induction on input word length. -/

section Relative

variable {k A B : Type*} [Field k]

/-- Splittings except for the final one (where the suffix is empty). -/
def skipFinal : List A → List (List A × List A)
  | [] => []
  | a :: w => ([], a :: w) :: (skipFinal w).map (fun (l,r) => (a :: l,r))

theorem splits_skipFinal (w : List A) :
    splits w = skipFinal w ++ [(w,[])] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [splits, skipFinal, ih]

theorem skipFinal_nonempty {w l r : List A} (h : (l,r) ∈ skipFinal w) : r ≠ [] := by
  induction w generalizing l r with
  | nil => simp [skipFinal] at h
  | cons a w ih =>
    rw [skipFinal, List.mem_cons] at h
    rcases h with e | h
    · rw [(Prod.mk.inj e).2]
      exact List.cons_ne_nil _ _
    · obtain ⟨⟨p,q⟩, hp, he⟩ := List.mem_map.mp h
      rw [← (Prod.mk.inj he).2]
      exact ih hp

/-- Both endpoints have been removed; this is used only on a nonempty
word. -/
def middle (a : A) (w : List A) : List (List A × List A) :=
  (skipFinal w).map (fun (l,r) => (a :: l,r))

theorem splits_ends (a : A) (w : List A) :
    splits (a :: w) = ([],a::w) :: (middle a w ++ [(a::w,[])]) := by
  simp [splits, middle, splits_skipFinal w]

theorem middle_lengths {a : A} {w l r : List A} (h : (l,r) ∈ middle a w) :
    l.length < (a :: w).length ∧ r.length < (a :: w).length := by
  obtain ⟨⟨p,q⟩, hp, he⟩ := List.mem_map.mp h
  have hq : q ≠ [] := skipFinal_nonempty hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have j : (a :: p,q) ∈ splits (a :: w) := by
    rw [splits_ends]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hlen := congrArg List.length (mem_splits.mp j)
  simp only [List.length_append, List.length_cons] at hlen ⊢
  have hq' := List.length_pos_iff.mpr hq
  omega

/-- A relative coderivation has a real equation in tensor products.
The sign convention is absorbed by G: in the odd graded case
G is F after the parity sign on the input. F and G need not equal. -/
def Relative (F G D : Words k A →ₗ[k] Words k B) : Prop :=
  deconcat.comp D = (TensorProduct.map D F + TensorProduct.map G D).comp deconcat

theorem Relative.apply {F G D : Words k A →ₗ[k] Words k B} (rel : Relative F G D)
    (x : Words k A) :
    deconcat (D x) = TensorProduct.map D F (deconcat x) + TensorProduct.map G D (deconcat x) :=
  LinearMap.congr_fun rel x

private theorem relat_primitive {F G D : Words k A →ₗ[k] Words k B}
    (rel : Relative F G D) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (a : A) (w : List A)
    (vanish : ∀ l, l.length < (a :: w).length → D (word l) = 0) :
    deconcat (D (word (a :: w))) = D (word (a :: w)) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] D (word (a :: w)) := by
  rw [rel.apply, deconcat_word, splits_ends]
  let V := fun p : List A × List A => word (k:=k) p.1 ⊗ₜ[k] word (k:=k) p.2
  let mid := ((middle a w).map V).sum
  have midDF : TensorProduct.map D F mid = 0 := by
    unfold mid
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨l,r⟩, hm, rfl⟩ := List.mem_map.mp hx
    rw [Function.comp_apply, TensorProduct.map_tmul, vanish _ (middle_lengths hm).1,
      TensorProduct.zero_tmul]
  have midGD : TensorProduct.map G D mid = 0 := by
    unfold mid
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨l,r⟩, hm, rfl⟩ := List.mem_map.mp hx
    rw [Function.comp_apply, TensorProduct.map_tmul, vanish _ (middle_lengths hm).2,
      TensorProduct.tmul_zero]
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
    List.sum_nil, add_zero, word_nil, map_add]
  change TensorProduct.map D F (1 ⊗ₜ[k] word (a :: w)) +
      (TensorProduct.map D F mid + TensorProduct.map D F (word (a :: w) ⊗ₜ[k] 1)) +
      (TensorProduct.map G D (1 ⊗ₜ[k] word (a :: w)) +
      (TensorProduct.map G D mid + TensorProduct.map G D (word (a :: w) ⊗ₜ[k] 1))) = _
  have d₀ : D 1 = 0 := vanish [] (by simp)
  rw [midDF, midGD]
  simp [TensorProduct.map_tmul, F₀, G₀, d₀]

/-- **Detection**, not a requested field: zero projection onto the
cogenerators implies the whole relative coderivation is zero.
Degree or characteristic hypotheses are not needed for this step. -/
theorem Relative.detect {F G D : Words k A →ₗ[k] Words k B}
    (rel : Relative F G D) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (vanish : corestrict.comp D = 0) : D = 0 := by
  have all : ∀ n (w : List A), w.length = n → D (word w) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      have hv : corestrict (D (word w)) = 0 := LinearMap.congr_fun vanish (word w)
      cases w with
      | nil =>
        have h := rel.apply 1
        rw [deconcat_one, TensorProduct.map_tmul, TensorProduct.map_tmul, F₀, G₀] at h
        exact primitive_detected _ h hv
      | cons a w =>
        exact primitive_detected _ (relat_primitive rel F₀ G₀ a w
          (fun t ht => ih _ (ht.trans_le hw.le) t rfl)) hv
  apply word_ext
  intro w
  exact all _ w rfl

private theorem tensor_sub_left (f g h : Words k A →ₗ[k] Words k B) :
    TensorProduct.map (f - g) h = TensorProduct.map f h - TensorProduct.map g h := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.sub_tmul]

private theorem tensor_sub_right (h f g : Words k A →ₗ[k] Words k B) :
    TensorProduct.map h (f - g) = TensorProduct.map h f - TensorProduct.map h g := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.tmul_sub]

/-- In particular corestriction determines a relative coderivation,
even over a base map that is not a quasi-isomorphism. -/
theorem Relative.ext {F G D E : Words k A →ₗ[k] Words k B}
    (rel : Relative F G D) (rel' : Relative F G E) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (same : corestrict.comp D = corestrict.comp E) : D = E := by
  have h : Relative F G (D - E) := by
    unfold Relative at *
    rw [LinearMap.comp_sub, rel, rel', tensor_sub_left, tensor_sub_right]
    simp only [LinearMap.add_comp, LinearMap.sub_comp]
    abel
  exact sub_eq_zero.mp (h.detect F₀ G₀ (by rw [LinearMap.comp_sub, same, sub_self]))

end Relative


/-! ## Koszul sign and the actual projected defect. -/

section Graded

variable {k A B : Type*} [Field k]

/-- (-1)^j, with signed integer degrees, evaluated by parity. -/
def koszulSign (k : Type*) [Field k] (j : ℤ) : k :=
  if j % 2 = 0 then 1 else -1

noncomputable def parity (g : A → ℤ) : Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun w => koszulSign k (degree g (FreeMonoid.toList w)) •
    word (FreeMonoid.toList w)

theorem parity_word (g : A → ℤ) (w : List A) :
    parity g (word (k:=k) w) = koszulSign k (degree g w) • word w := by
  let v : FreeMonoid A → Words k A := fun w =>
    koszulSign k (degree g (FreeMonoid.toList w)) • word (FreeMonoid.toList w)
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)

theorem parity_one (g : A → ℤ) : parity g (1 : Words k A) = 1 := by
  rw [← word_nil, parity_word]
  simp [koszulSign, degree, word_nil]

theorem coeff_parity (g : A → ℤ) (w : List A) (x : Words k A) :
    coeff w (parity g x) = koszulSign k (degree g w) • coeff w x := by
  classical
  have eq : (coeff (k:=k) w).comp (parity g) =
      koszulSign k (degree g w) • coeff w := by
    apply word_ext
    intro p
    simp only [LinearMap.comp_apply, parity_word, map_smul, LinearMap.smul_apply, coeff_word]
    by_cases h : w = p <;> simp [h]
  exact LinearMap.congr_fun eq x

theorem parity_grade {g : A → ℤ} {i : ℤ} {x : Words k A} (hx : x ∈ Homogeneous k g i) :
    parity g x = koszulSign k i • x := by
  apply Finsupp.ext
  intro w
  have he := coeff_parity g (FreeMonoid.toList w) x
  change parity g x w = koszulSign k (degree g (FreeMonoid.toList w)) • x w at he
  rw [he]
  change koszulSign k (degree g (FreeMonoid.toList w)) • x w = koszulSign k i • x w
  by_cases hm : w ∈ x.support
  · have h : degree g (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp hx hm
    rw [h]
  · have h : x w = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hm
    rw [h, smul_zero, smul_zero]

/-- The Koszul sign commutes with a degree-zero Taylor morphism.
We use suspended internal weight, not tensor length, for this step. -/
theorem parity_natural (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w) :
    (parity h).comp (expand f) = (expand f).comp (parity g) := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply, parity_word, parity_grade (expand_word_grade f g h grade w),
    map_smul]

/-- The grade-one coderivation identity, including the Koszul sign on
the first tensor factor of its right-hand summand. Square-zero is not
needed for the detection result. -/
def Odd (g : A → ℤ) (b : Words k A →ₗ[k] Words k A) : Prop :=
  Relative LinearMap.id (parity g) b

noncomputable def defect (F : Words k A →ₗ[k] Words k B)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B) :
    Words k A →ₗ[k] Words k B :=
  b'.comp F - F.comp b

private theorem post_coderivation {F : Words k A →ₗ[k] Words k B}
    (coal : deconcat.comp F = (TensorProduct.map F F).comp deconcat)
    {b' : Words k B →ₗ[k] Words k B} {h : B → ℤ} (odd : Odd h b') :
    deconcat.comp (b'.comp F) =
      (TensorProduct.map (b'.comp F) F + TensorProduct.map ((parity h).comp F) (b'.comp F)).comp
        deconcat := by
  unfold Odd Relative at odd
  rw [← LinearMap.comp_assoc, odd, LinearMap.comp_assoc, coal]
  simp only [← LinearMap.comp_assoc, LinearMap.add_comp, ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem pre_coderivation {F : Words k A →ₗ[k] Words k B}
    (coal : deconcat.comp F = (TensorProduct.map F F).comp deconcat)
    {b : Words k A →ₗ[k] Words k A} {g : A → ℤ} (odd : Odd g b) :
    deconcat.comp (F.comp b) =
      (TensorProduct.map (F.comp b) F + TensorProduct.map (F.comp (parity g)) (F.comp b)).comp
        deconcat := by
  unfold Odd Relative at odd
  rw [← LinearMap.comp_assoc, coal, LinearMap.comp_assoc, odd]
  simp only [← LinearMap.comp_assoc, LinearMap.comp_add, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- The error itself is a relative coderivation, derived by subtraction
from the odd coderivation laws with the same transported parity sign. -/
theorem defect_relative (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {b : Words k A →ₗ[k] Words k A} {b' : Words k B →ₗ[k] Words k B}
    (odd : Odd g b) (odd' : Odd h b') :
    Relative (expand f) ((expand f).comp (parity g)) (defect (expand f) b b') := by
  unfold Relative defect
  rw [LinearMap.comp_sub, post_coderivation (expand_is_coalgebra f) odd',
    pre_coderivation (expand_is_coalgebra f) odd, parity_natural f g h grade,
    tensor_sub_left, tensor_sub_right]
  simp only [LinearMap.add_comp, LinearMap.sub_comp]
  abel

/-- The cogenerator error is zero if and only if the two full bar
differentials commute with the Taylor map, as used in Lemma 4.5. -/
theorem corestrict_defect_iff (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {b : Words k A →ₗ[k] Words k A} {b' : Words k B →ₗ[k] Words k B}
    (odd : Odd g b) (odd' : Odd h b') :
    corestrict.comp (defect (expand f) b b') = 0 ↔ b'.comp (expand f) = (expand f).comp b := by
  constructor
  · intro z
    have h0 : expand f (1 : Words k A) = 1 := expand_empty f
    have h1 : ((expand f).comp (parity g)) 1 = 1 := by
      rw [LinearMap.comp_apply, parity_one, h0]
    exact sub_eq_zero.mp ((defect_relative f g h grade odd odd').detect h0 h1 z)
  · intro comm
    rw [defect, comm, sub_self, LinearMap.comp_zero]

end Graded


/-! ## Restrict the error to the new layer once the lower map commutes. -/

section Layer

variable {k A B : Type*} [Field k]

private theorem corestrict_letter (x : Letters k A) :
    corestrict (letter x) = x := by
  have h : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply, letter_single, map_smul, corestrict_word,
      Finsupp.smul_single', mul_one, LinearMap.id_apply]
  exact LinearMap.congr_fun h x

private theorem corestrict_of_other_length {x : Words k A} {n : ℕ}
    (hx : x ∈ Supported k (fun w => w.length = n)) (h : n ≠ 1) :
    corestrict x = 0 := by
  apply Finsupp.ext
  intro a
  rw [corestrict_coeff, Finsupp.zero_apply, coeff_eval]
  by_contra hn
  have eq : (FreeMonoid.toList (FreeMonoid.ofList [a])).length = n :=
    (Finsupp.mem_supported k x).mp hx (Finsupp.mem_support_iff.mpr hn)
  exact h eq.symm

/-- The genuine quotient on tensors induced by a projection of the
letter-space intertwines the projection to cogenerators. -/
theorem corestrict_diagonal (u : Letters k A →ₗ[k] Letters k B) :
    corestrict.comp (diagonal u).toLinearMap = u.comp corestrict := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, diagonal_word, corestrict_word]
  cases w with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← word_nil, corestrict_word, map_zero]
  | cons a w =>
    cases w with
    | nil => simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, corestrict_letter]
    | cons a' w =>
      rw [map_zero]
      exact corestrict_of_other_length (product_length (fun j => u (Finsupp.single j 1)) _)
        (by simp)

/-- Projection to a set of basis letters. The complementary omitted
letters remain in the same coordinate space; keeping a subspace this
way is equivalent to deleting the other basis vectors and re-including. -/
noncomputable def select (keep : B → Bool) : Letters k B →ₗ[k] Letters k B where
  toFun x := x.filter (fun a => keep a = true)
  map_add' _ _ := Finsupp.filter_add
  map_smul' c x := by
    apply Finsupp.ext
    intro a
    simp only [Finsupp.filter_apply, Finsupp.smul_apply]
    split <;> simp

theorem select_complement (keep : B → Bool) :
    (select keep + select (fun a => !(keep a)) : Letters k B →ₗ[k] Letters k B) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro a
  simp only [select, LinearMap.add_apply, Finsupp.add_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Finsupp.filter_apply, LinearMap.id_apply]
  by_cases h : keep a = true
  · simp [h]
  · simp [Bool.eq_false_of_not_eq_true h]

/-- When the projected defect is already zero on the retained
truncation, it is enough to read only the omitted cogenerators.
The vanishing on the retained cogenerators is *derived* from the
actual tensor projection, not required as an extra premise. -/
theorem corestrict_of_lower_and_layer (D : Words k A →ₗ[k] Words k B) (keep : B → Bool)
    (lower : (diagonal (select keep)).toLinearMap.comp D = 0)
    (layer : (select (fun a => !(keep a))).comp (corestrict.comp D) = 0) :
    corestrict.comp D = 0 := by
  have retained : (select keep).comp (corestrict.comp D) = 0 := by
    rw [← LinearMap.comp_assoc, ← corestrict_diagonal, LinearMap.comp_assoc,
      lower, LinearMap.comp_zero]
  calc
    corestrict.comp D = ((select keep) + (select (fun a => !(keep a)))).comp
        (corestrict.comp D) := by rw [select_complement, LinearMap.id_comp]
    _ = 0 := by rw [LinearMap.add_comp, retained, layer, add_zero]

/-- Lower cancellation in the diagram π'F=fπ, supplied that π and π'
intertwine the codifferentials and the specified lower map f is a
chain map. The π' here can be the tensor projection above, not a left
inverse to the inclusion. -/
theorem lower_defect_zero {A₀ B₀ : Type*}
    (F : Words k A →ₗ[k] Words k B) (f : Words k A₀ →ₗ[k] Words k B₀)
    (p : Words k A →ₗ[k] Words k A₀) (q : Words k B →ₗ[k] Words k B₀)
    (b : Words k A →ₗ[k] Words k A) (b' : Words k B →ₗ[k] Words k B)
    (a : Words k A₀ →ₗ[k] Words k A₀) (a' : Words k B₀ →ₗ[k] Words k B₀)
    (lift : q.comp F = f.comp p)
    (l : p.comp b = a.comp p) (r : q.comp b' = a'.comp q)
    (chain : a'.comp f = f.comp a) : q.comp (defect F b b') = 0 := by
  unfold defect
  rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, r, LinearMap.comp_assoc, lift,
    ← LinearMap.comp_assoc, chain, LinearMap.comp_assoc, ← l,
    ← LinearMap.comp_assoc, ← lift, LinearMap.comp_assoc, sub_self]

/-- Literal detector for a lift whose defect already vanishes in the
lower truncation: only the newly added basis layer needs inspecting. -/
theorem layer_defect_iff (f : List A → Letters k B) (g : A → ℤ) (h : B → ℤ)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    {b : Words k A →ₗ[k] Words k A} {b' : Words k B →ₗ[k] Words k B}
    (odd : Odd g b) (odd' : Odd h b') (keep : B → Bool)
    (lower : (diagonal (select keep)).toLinearMap.comp (defect (expand f) b b') = 0) :
    (select (fun a => !(keep a))).comp (corestrict.comp (defect (expand f) b b')) = 0 ↔
      b'.comp (expand f) = (expand f).comp b := by
  constructor
  · intro layer
    exact (corestrict_defect_iff f g h grade odd odd').mp
      (corestrict_of_lower_and_layer _ keep lower layer)
  · intro comm
    rw [(corestrict_defect_iff f g h grade odd odd').mpr comm, LinearMap.comp_zero]

end Layer


/-! ## Negative controls. -/

section Controls

open scoped TensorProduct

variable {k A : Type*} [Field k]

/-- A length-two word has zero corestriction but is not primitive.
In particular corestriction detects relative coderivations, not
arbitrary linear maps into tensor words. -/
theorem word_pair_control (a b : A) :
    corestrict (word (k:=k) [a,b]) = 0 ∧
      deconcat (word (k:=k) [a,b]) ≠ word [a,b] ⊗ₜ[k] 1 + 1 ⊗ₜ[k] word [a,b] := by
  classical
  have zero : corestrict (word (k:=k) [a,b]) = 0 := corestrict_word [a,b]
  refine ⟨zero, fun h => ?_⟩
  have killed := primitive_detected _ h zero
  have test : (coeff (k:=k) [a,b]) (word [a,b]) = 1 := by rw [coeff_word, if_pos rfl]
  rw [killed, map_zero] at test
  exact zero_ne_one test

/-- A word of length two may have *odd negative suspended degree*.
Taking parity of tensor length would give the wrong sign here. -/
theorem negative_odd_control (a b : A) (g : A → ℤ) (odd : g a + g b = -3) :
    parity g (word (k:=k) [a,b]) = -word [a,b] := by
  rw [parity_word]
  have eq : degree g [a,b] = -3 := by simpa [degree] using odd
  rw [eq, koszulSign, if_neg (by decide), neg_one_smul]

end Controls

#print axioms pairCoeff_deconcat
#print axioms corestrict_coeff
#print axioms primitive_detected
#print axioms middle_lengths
#print axioms Relative.detect
#print axioms Relative.ext
#print axioms parity_natural
#print axioms defect_relative
#print axioms corestrict_defect_iff
#print axioms corestrict_diagonal
#print axioms corestrict_of_lower_and_layer
#print axioms lower_defect_zero
#print axioms layer_defect_iff
#print axioms word_pair_control
#print axioms negative_odd_control

end HigherReconstruction.BarCoderivation


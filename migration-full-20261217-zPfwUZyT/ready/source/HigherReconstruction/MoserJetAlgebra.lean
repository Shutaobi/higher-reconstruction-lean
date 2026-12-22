import HigherReconstruction.MoserInverseLimit

/-! Concrete finite word algebras used by the §7 transporter construction:
quotient by equality of jets, not a supplied multiplication. -/
noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k] {w : X → ℕ}

@[simp] theorem trunc_pad {n : ℕ} (J : Truncated k X w n) :
    trunc n ⟨pad J.val, pad_good J⟩ = J :=
  Subtype.ext (cut_pad J.val)

theorem trunc_surj (n : ℕ) :
    Function.Surjective (trunc (k:=k) (X:=X) (w:=w) n) :=
  fun J => ⟨⟨pad J.val, pad_good J⟩, trunc_pad J⟩

theorem fMul_assoc (P Q R : Finished k X w) :
    fMul (fMul P Q) R = fMul P (fMul Q R) :=
  Subtype.ext (times_assoc P.val Q.val R.val)

theorem jMul_assoc {n : ℕ} (P Q R : Truncated k X w n) :
    jMul (jMul P Q) R = jMul P (jMul Q R) := by
  obtain ⟨P,rfl⟩ := trunc_surj n P
  obtain ⟨Q,rfl⟩ := trunc_surj n Q
  obtain ⟨R,rfl⟩ := trunc_surj n R
  simp only [← trunc_mul, fMul_assoc]

theorem f_left_distrib (P Q R : Finished k X w) :
    fMul P (fAdd Q R) = fAdd (fMul P Q) (fMul P R) := by
  apply Subtype.ext
  funext d
  change times P.val (Q.val+R.val) d =
    times P.val Q.val d + times P.val R.val d
  unfold times
  simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem f_right_distrib (P Q R : Finished k X w) :
    fMul (fAdd P Q) R = fAdd (fMul P R) (fMul Q R) := by
  apply Subtype.ext
  funext d
  change times (P.val+Q.val) R.val d =
    times P.val R.val d + times Q.val R.val d
  unfold times
  simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

theorem j_left_distrib {n : ℕ} (P Q R : Truncated k X w n) :
    jMul P (jAdd Q R) = jAdd (jMul P Q) (jMul P R) := by
  obtain ⟨P,rfl⟩ := trunc_surj n P
  obtain ⟨Q,rfl⟩ := trunc_surj n Q
  obtain ⟨R,rfl⟩ := trunc_surj n R
  simp only [← trunc_add, ← trunc_mul, f_left_distrib]

theorem j_right_distrib {n : ℕ} (P Q R : Truncated k X w n) :
    jMul (jAdd P Q) R = jAdd (jMul P R) (jMul Q R) := by
  obtain ⟨P,rfl⟩ := trunc_surj n P
  obtain ⟨Q,rfl⟩ := trunc_surj n Q
  obtain ⟨R,rfl⟩ := trunc_surj n R
  simp only [← trunc_add, ← trunc_mul, f_right_distrib]

theorem cat_word_nil_left (P : Poly k X) :
    cat k X (word k []) P = P := by
  induction P using word_ind with
  | one u => rw [cat_word, List.nil_append]
  | zero => simp
  | add p q hp hq => rw [map_add,hp,hq]
  | smul a p hp => rw [map_smul,hp]

theorem cat_word_nil_right (P : Poly k X) :
    cat k X P (word k []) = P := by
  induction P using word_ind with
  | one u => rw [cat_word, List.append_nil]
  | zero => simp
  | add p q hp hq => rw [map_add,LinearMap.add_apply,hp,hq]
  | smul a p hp => rw [map_smul,LinearMap.smul_apply,hp]

theorem f_one_mul (P : Finished k X w) : fMul fUnit P = P := by
  apply Subtype.ext
  funext d
  change times (scalarUnit k X) P.val d = P.val d
  unfold times scalarUnit
  rw [Finset.sum_eq_single_of_mem (0,d) (Finset.mem_antidiagonal.mpr (Nat.zero_add d))]
  · simp [put_at, cat_word_nil_left]
  · intro a ha he
    have hz : a.1 ≠ 0 := by
      intro h
      apply he
      apply Prod.ext h
      simpa [h] using Finset.mem_antidiagonal.mp ha
    simp [put_at, hz]

theorem f_mul_one (P : Finished k X w) : fMul P fUnit = P := by
  apply Subtype.ext
  funext d
  change times P.val (scalarUnit k X) d = P.val d
  unfold times scalarUnit
  rw [Finset.sum_eq_single_of_mem (d,0) (Finset.mem_antidiagonal.mpr (Nat.add_zero d))]
  · simp [put_at, cat_word_nil_right]
  · intro a ha he
    have hz : a.2 ≠ 0 := by
      intro h
      apply he
      apply Prod.ext _ h
      simpa [h] using Finset.mem_antidiagonal.mp ha
    simp [put_at, hz]

theorem j_one_mul {n : ℕ} (P : Truncated k X w n) : jMul (trunc n fUnit) P = P := by
  obtain ⟨P,rfl⟩ := trunc_surj n P
  rw [← trunc_mul, f_one_mul]

theorem j_mul_one {n : ℕ} (P : Truncated k X w n) : jMul P (trunc n fUnit) = P := by
  obtain ⟨P,rfl⟩ := trunc_surj n P
  rw [← trunc_mul, f_mul_one]

theorem rest_mul {m n : ℕ} (h : n ≤ m) (P Q : Truncated k X w m) :
    rest h (jMul P Q) = jMul (rest h P) (rest h Q) := by
  obtain ⟨P,rfl⟩ := trunc_surj m P
  obtain ⟨Q,rfl⟩ := trunc_surj m Q
  simp only [← trunc_mul, rest_trunc]

theorem rest_surj {m n : ℕ} (h : n ≤ m) :
    Function.Surjective (rest (k:=k) (X:=X) (w:=w) h) := by
  intro Q
  obtain ⟨P,rfl⟩ := trunc_surj n Q
  exact ⟨trunc m P, rest_trunc h P⟩

/-- Equality modulo the length-n coefficients is exactly the projection
kernel relation, so the finite objects are the corresponding quotient. -/
def jetSetoid (k X : Type*) [Field k] (w : X → ℕ) (n : ℕ) :
    Setoid (Finished k X w) where
  r P Q := trunc n P = trunc n Q
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h e => h.trans e⟩

def jetQuotient (k X : Type*) [Field k] (w : X → ℕ) (n : ℕ) :
    Quotient (jetSetoid k X w n) ≃ Truncated k X w n where
  toFun := Quotient.lift (trunc n) (fun _ _ h => h)
  invFun J := Quotient.mk _ ⟨pad J.val, pad_good J⟩
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      exact trunc_pad (trunc n P)
  right_inv J := trunc_pad J

theorem cut_iff_words (n : ℕ) (P Q : Finished k X (fun _ : X => 1)) :
    trunc n P = trunc n Q ↔
      ∀ u : List X, u.length < n → P.val u.length u = Q.val u.length u := by
  constructor
  · intro h u hu
    exact congrArg (fun J : Truncated k X (fun _ : X => 1) n => J.val ⟨u.length,hu⟩ u) h
  · intro h
    apply Subtype.ext
    funext i
    apply Finsupp.ext
    intro u
    change P.val i.val u = Q.val i.val u
    by_cases hi : u.length = i.val
    · rw [← hi]
      exact h u (hi.symm ▸ i.isLt)
    · have hn : wt (fun _ : X => 1) u ≠ i.val := by rwa [unitWeight]
      exact (homogeneous_support (P.property i.val) hn).trans
        (homogeneous_support (Q.property i.val) hn).symm

end HigherReconstruction.Moser.InverseLimit
#print axioms HigherReconstruction.Moser.InverseLimit.trunc_surj
#print axioms HigherReconstruction.Moser.InverseLimit.jMul_assoc
#print axioms HigherReconstruction.Moser.InverseLimit.j_left_distrib
#print axioms HigherReconstruction.Moser.InverseLimit.j_right_distrib
#print axioms HigherReconstruction.Moser.InverseLimit.j_one_mul
#print axioms HigherReconstruction.Moser.InverseLimit.j_mul_one
#print axioms HigherReconstruction.Moser.InverseLimit.rest_mul
#print axioms HigherReconstruction.Moser.InverseLimit.rest_surj
#print axioms HigherReconstruction.Moser.InverseLimit.jetQuotient
#print axioms HigherReconstruction.Moser.InverseLimit.cut_iff_words

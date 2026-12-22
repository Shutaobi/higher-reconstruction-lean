import HigherReconstruction.PeifferAdjoin

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


/-! Evaluate words on a vacuum in weights 0, 1, 2. This representation of
the unrestricted quotient is the independent retraction that rules out
additional relations, not a definition of a homogeneous component. -/

abbrev State := Λ × X.words.U × X.words.V

def equiv0 (a : Λ) : Module.End k X.State :=
  (LinearMap.mul k Λ a).prodMap ((X.words.l a).prodMap (X.words.l₂ a))

theorem equiv0_apply (a : Λ) (p : X.State) :
    X.equiv0 a p = (a*p.1, X.words.l a p.2.1, X.words.l₂ a p.2.2) := rfl

theorem l₂_one (v : X.words.V) : X.words.l₂ 1 v = v := by
  induction v using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x y =>
    change IdempotentWords.first (B := X.words.C ⊗[k] X.words.R) X.words.shiftL 1
      (x ⊗ₜ[k] y) = x ⊗ₜ[k] y
    rw [IdempotentWords.first_pure]
    exact congrArg (fun z => z ⊗ₜ[k] y) (Subtype.ext (one_mul x.val))
  | add u w hu hw => rw [map_add, hu, hw]

theorem l₂_mul (a b : Λ) (v : X.words.V) :
    X.words.l₂ a (X.words.l₂ b v) = X.words.l₂ (a*b) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change IdempotentWords.first X.words.shiftL a
      (IdempotentWords.first X.words.shiftL b (x ⊗ₜ[k] y)) =
      IdempotentWords.first X.words.shiftL (a*b) (x ⊗ₜ[k] y)
    rw [IdempotentWords.first_pure, IdempotentWords.first_pure, IdempotentWords.first_pure]
    exact congrArg (fun z => z ⊗ₜ[k] y) (Subtype.ext (mul_assoc a b x.val).symm)
  | add u w hu hw => rw [map_add, map_add, hu, hw, map_add]

theorem l_one (u : X.words.U) : X.words.l 1 u = u := by
  have h := X.words.scalar.left 1 u
  simpa only [map_one, one_smul] using h

def coeffAction : Λ →ₐ[k] Module.End k X.State :=
  AlgHom.ofLinearMap
    { toFun := X.equiv0
      map_add' a b := by
        apply LinearMap.ext
        intro p
        simp only [equiv0_apply, LinearMap.add_apply, add_mul, map_add, Prod.mk_add_mk]
      map_smul' c a := by
        apply LinearMap.ext
        intro p
        simp only [equiv0_apply, LinearMap.smul_apply, smul_mul_assoc, map_smul, Prod.smul_mk,
          RingHom.id_apply] }
    (by
      apply LinearMap.ext
      intro p
      change X.equiv0 1 p = p
      simp only [equiv0_apply, one_mul, X.l_one, X.l₂_one, Prod.eta])
    (by
      intro a b
      apply LinearMap.ext
      intro p
      change X.equiv0 (a*b) p = X.equiv0 a (X.equiv0 b p)
      simp only [equiv0_apply, X.l₂_mul, mul_assoc]
      exact congrArg (fun z => (a * (b*p.1), z, X.words.l₂ (a*b) p.2.2))
        (X.words.act.ll a b p.2.1).symm)

theorem coeffAction_apply (a : Λ) (p : X.State) :
    X.coeffAction a p = (a*p.1, X.words.l a p.2.1, X.words.l₂ a p.2.2) := rfl

def shift : Module.End k X.State :=
  (0 : X.State →ₗ[k] Λ).prod
    (((X.words.r.flip X.words.h).comp (LinearMap.fst k Λ (X.words.U × X.words.V))).prod
      ((X.words.product X.words.h).comp
        ((LinearMap.fst k X.words.U X.words.V).comp (LinearMap.snd k Λ (X.words.U × X.words.V)))))

theorem shift_apply (p : X.State) :
    X.shift p = (0, X.words.r p.1 X.words.h, X.words.product X.words.h p.2.1) := rfl

theorem l_h₀ (a : Λ) :
    X.words.l X.e (X.words.r a X.words.h) = X.words.r a X.words.h := by
  have h := X.words.act.lr X.e a X.words.h
  change X.words.l X.e (X.words.r a X.words.h) =
    X.words.r a (X.words.l X.e X.words.h) at h
  rw [X.words.eh] at h
  exact h

theorem r_h₀ (a : Λ) : X.words.r (X.e*a) X.words.h = X.words.r a X.words.h := by
  have h := X.words.act.rr X.e a X.words.h
  change X.words.r a (X.words.r X.e X.words.h) = _ at h
  rw [X.words.he_right] at h
  exact h.symm

theorem l_h₁ (u : X.words.U) :
    X.words.l₂ X.e (X.words.product X.words.h u) = X.words.product X.words.h u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [IdempotentWords.h, IdempotentWords.word, X.words.product_pure, X.words.l₂_pure]
    have h : X.words.shiftL X.e (X.words.cutL X.e) = X.words.cutL X.e := by
      apply Subtype.ext
      change X.e * (X.e*X.e) = X.e*X.e
      exact congrArg (X.e * ·) X.words.he
    rw [h]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem r_h₁ (u : X.words.U) :
    X.words.product X.words.h (X.words.l X.e u) = X.words.product X.words.h u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [X.words.l_pure, IdempotentWords.h, IdempotentWords.word, X.words.product_pure,
      X.words.product_pure]
    have h : X.words.RL (X.words.cutR X.e) (X.words.shiftL X.e x) =
        X.words.RL (X.words.cutR X.e) x := by
      apply Subtype.ext
      change X.e * X.e * (X.e * x.val) = X.e * X.e * x.val
      have he : X.e * X.e = X.e := X.words.he
      calc
        X.e * X.e * (X.e * x.val) = X.e * (X.e * x.val) := congrArg (· * (X.e * x.val)) he
        _ = X.e * X.e * x.val := (mul_assoc X.e X.e x.val).symm
    rw [h]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

def representation : X.Q →ₐ[k] Module.End k X.State :=
  X.eval X.coeffAction X.shift
    (by
      apply LinearMap.ext
      intro p
      simp only [Module.End.mul_apply, coeffAction_apply, shift_apply, mul_zero, l_h₀, l_h₁])
    (by
      apply LinearMap.ext
      intro p
      simp only [Module.End.mul_apply, coeffAction_apply, shift_apply, r_h₀, r_h₁])

theorem representation_i (a : Λ) : X.representation (X.i a) = X.coeffAction a :=
  X.eval_i _ _ _ _ a

theorem representation_h : X.representation X.hc = X.shift := X.eval_hc _ _ _ _

/-- Independent evaluation on the vacuum of no h's. -/
def vacuum : X.Q →ₗ[k] X.State :=
  (LinearMap.applyₗ (1,0,0)).comp X.representation.toLinearMap

theorem vacuum_i (a : Λ) : X.vacuum (X.i a) = (a,0,0) := by
  change X.representation (X.i a) (1,0,0) = _
  rw [representation_i, coeffAction_apply, mul_one, map_zero, map_zero]

theorem vacuum_one (x y : Λ) :
    X.vacuum (X.i x * (X.hc * X.i y)) = (0, X.words.word x y, 0) := by
  change X.representation (X.i x * (X.hc * X.i y)) (1,0,0) = _
  simp only [map_mul, representation_i, representation_h, Module.End.mul_apply,
    coeffAction_apply, shift_apply, mul_one, mul_zero, map_zero]
  have h := X.words.act.lr x y X.words.h
  change X.words.l x (X.words.r y X.words.h) = _ at h
  exact congrArg (fun w => (0,w,0)) (h.trans (X.words.xhy x y))

theorem h₁_word (a y : Λ) : X.words.product X.words.h (X.words.word a y) =
    X.words.double X.e a y := by
  rw [IdempotentWords.h, IdempotentWords.word, IdempotentWords.word, X.words.product_pure,
    IdempotentWords.double]
  have h : X.words.RL (X.words.cutR X.e) (X.words.cutL a) = X.words.cutC a := by
    apply Subtype.ext
    change X.e * X.e * (a*X.e) = X.e * a * X.e
    rw [X.words.he, mul_assoc]
  rw [h]

theorem l₂_double (x a b y : Λ) :
    X.words.l₂ x (X.words.double a b y) = X.words.double (x*a) b y := by
  rw [IdempotentWords.double, X.words.l₂_pure, IdempotentWords.double]
  exact congrArg (fun z => z ⊗ₜ[k] (X.words.cutC b ⊗ₜ[k] X.words.cutR y))
    (Subtype.ext (mul_assoc x a X.e).symm)

theorem vacuum_two (x a y : Λ) :
    X.vacuum (X.i x * (X.hc * (X.i a * (X.hc * X.i y)))) = (0,0,X.words.double x a y) := by
  have h : X.representation (X.i a * (X.hc * X.i y)) (1,0,0) = (0,X.words.word a y,0) :=
    X.vacuum_one a y
  change X.representation (X.i x * (X.hc * (X.i a * (X.hc * X.i y)))) (1,0,0) = _
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, h,
    representation_i, representation_h, coeffAction_apply, shift_apply, mul_zero]
  change (0, X.words.l x (X.words.r 0 X.words.h),
    X.words.l₂ x (X.words.product X.words.h (X.words.word a y))) = _
  rw [map_zero, LinearMap.zero_apply, map_zero, h₁_word, l₂_double]
  have h' : X.words.double (x*X.e) a y = X.words.double x a y := by
    rw [IdempotentWords.double, IdempotentWords.double]
    exact congrArg (fun z => z ⊗ₜ[k] (X.words.cutC a ⊗ₜ[k] X.words.cutR y))
      (X.words.cutL_fixed (X.words.cutL x))
  rw [h']

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


def iSub (A : Submodule k Λ) : A →ₗ[k] X.Q := X.i.toLinearMap.comp A.subtype

def encodeWord1 (A B : Submodule k Λ) : A ⊗[k] B →ₗ[k] X.Q :=
  TensorProduct.lift ((LinearMap.mul k X.Q).compl₁₂ (X.iSub A)
    ((LinearMap.mul k X.Q X.hc).comp (X.iSub B)))

def in1 : X.words.U →ₗ[k] X.Q := X.encodeWord1 X.words.L X.words.R

def in2 : X.words.V →ₗ[k] X.Q :=
  TensorProduct.lift ((LinearMap.mul k X.Q).compl₁₂ (X.iSub X.words.L)
    ((LinearMap.mul k X.Q X.hc).comp (X.encodeWord1 X.words.C X.words.R)))

theorem in1_pure (x : X.words.L) (y : X.words.R) :
    X.in1 (x ⊗ₜ[k] y) = X.i x.val * (X.hc * X.i y.val) := by
  rw [in1, encodeWord1, TensorProduct.lift.tmul]
  rfl

theorem in2_pure (x : X.words.L) (a : X.words.C) (y : X.words.R) :
    X.in2 (x ⊗ₜ[k] (a ⊗ₜ[k] y)) = X.i x.val * (X.hc * (X.i a.val * (X.hc * X.i y.val))) := by
  rw [in2, TensorProduct.lift.tmul]
  change X.i x.val * (X.hc * X.encodeWord1 X.words.C X.words.R (a ⊗ₜ[k] y)) = _
  rw [encodeWord1, TensorProduct.lift.tmul]
  rfl

theorem absorbLeft (x : Λ) : X.i (x*X.e) * X.hc = X.i x * X.hc := by
  rw [map_mul, mul_assoc, X.eh]

theorem absorbRight (x : Λ) : X.hc * X.i (X.e*x) = X.hc * X.i x := by
  rw [map_mul, ← mul_assoc, X.he]

theorem in1_word (x y : Λ) :
    X.in1 (X.words.word x y) = X.word (.more x (.atom y)) := by
  rw [IdempotentWords.word, X.in1_pure]
  change X.i (x*X.e) * (X.hc * X.i (X.e*y)) = (X.i x * X.hc) * X.i y
  rw [X.absorbRight, ← mul_assoc, X.absorbLeft]

theorem in2_word (x a y : Λ) :
    X.in2 (X.words.double x a y) = X.word (.more x (.more a (.atom y))) := by
  rw [IdempotentWords.double, X.in2_pure]
  change X.i (x*X.e) * (X.hc * (X.i (X.e*a*X.e) * (X.hc * X.i (X.e*y)))) =
    (X.i x * X.hc) * ((X.i a * X.hc) * X.i y)
  rw [X.absorbRight, ← mul_assoc (X.i (X.e*a*X.e)), X.absorbLeft, mul_assoc,
    ← mul_assoc X.hc, X.absorbRight, mul_assoc, ← mul_assoc (X.i (x*X.e)), X.absorbLeft]
  simp only [mul_assoc]

def out0 : X.Q →ₗ[k] Λ := (LinearMap.fst k Λ (X.words.U × X.words.V)).comp X.vacuum

def out1 : X.Q →ₗ[k] X.words.U :=
  (LinearMap.fst k X.words.U X.words.V).comp
    ((LinearMap.snd k Λ (X.words.U × X.words.V)).comp X.vacuum)

def out2 : X.Q →ₗ[k] X.words.V :=
  (LinearMap.snd k X.words.U X.words.V).comp
    ((LinearMap.snd k Λ (X.words.U × X.words.V)).comp X.vacuum)

theorem out0_i (a : Λ) : X.out0 (X.i a) = a := by
  change (X.vacuum (X.i a)).1 = _
  rw [X.vacuum_i]

theorem out1_in1 (u : X.words.U) : X.out1 (X.in1 u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change (X.vacuum (X.in1 (x ⊗ₜ[k] y))).2.1 = _
    rw [X.in1_pure, X.vacuum_one, X.words.word_pure]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem out2_in2 (u : X.words.V) : X.out2 (X.in2 u) = u := by
  refine X.words.span2 (fun t => X.out2 (X.in2 t) = t) (by simp) ?_ ?_ u
  · intro x a y hx ha ha' hy
    let x₀ : X.words.L := ⟨x, hx⟩
    let a₀ : X.words.C := ⟨a, ha', ha⟩
    let y₀ : X.words.R := ⟨y, hy⟩
    change (X.vacuum (X.in2 (X.words.double x₀.val a₀.val y₀.val))).2.2 = _
    rw [X.words.double_pure, X.in2_pure, X.vacuum_two]
    exact X.words.double_pure x₀ a₀ y₀
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]

theorem mem_in1 (u : X.words.U) : X.in1 u ∈ X.piece 1 := by
  refine X.words.span1 (fun t => X.in1 t ∈ X.piece 1) (by simp) ?_ ?_ u
  · intro x y _ _
    rw [X.in1_word]
    exact X.word_mem _
  · intro u v hu hv
    rw [map_add]
    exact (X.piece 1).add_mem hu hv

theorem mem_in2 (u : X.words.V) : X.in2 u ∈ X.piece 2 := by
  refine X.words.span2 (fun t => X.in2 t ∈ X.piece 2) (by simp) ?_ ?_ u
  · intro x a y _ _ _ _
    rw [X.in2_word]
    exact X.word_mem _
  · intro u v hu hv
    rw [map_add]
    exact (X.piece 2).add_mem hu hv

theorem all_words_range {A : Type*} [AddCommMonoid A] [Module k A] (f : A →ₗ[k] X.Q)
    {n : ℕ} (h : ∀ w : Word Λ n, ∃ x, f x = X.word w) :
    X.piece n ≤ LinearMap.range f :=
  Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact h w)

theorem onto0 (q : X.piece 0) : ∃ a, X.i a = q.val := by
  have h : X.piece 0 ≤ LinearMap.range X.i.toLinearMap := X.all_words_range _ (by
    intro w
    cases w with | atom a => exact ⟨a,rfl⟩)
  exact h q.property

theorem onto1 (q : X.piece 1) : ∃ u, X.in1 u = q.val := by
  have h : X.piece 1 ≤ LinearMap.range X.in1 := X.all_words_range _ (by
    intro w
    cases w with
    | more x w => cases w with | atom y => exact ⟨X.words.word x y, X.in1_word x y⟩)
  exact h q.property

theorem onto2 (q : X.piece 2) : ∃ u, X.in2 u = q.val := by
  have h : X.piece 2 ≤ LinearMap.range X.in2 := X.all_words_range _ (by
    intro w
    cases w with
    | more x w =>
      cases w with
      | more a w => cases w with | atom y => exact ⟨X.words.double x a y, X.in2_word x a y⟩)
  exact h q.property

/-- The map is onto the independently defined weight zero submodule. -/
def degree0 : Λ ≃ₗ[k] X.piece 0 :=
  LinearEquiv.ofBijective (X.i.toLinearMap.codRestrict (X.piece 0) X.i_mem)
    ⟨fun a b h => (X.out0_i a).symm.trans ((congrArg (fun q : X.piece 0 => X.out0 q.val) h).trans
      (X.out0_i b)), fun q => by
      obtain ⟨a,ha⟩ := X.onto0 q
      exact ⟨a,Subtype.ext ha⟩⟩

def degree1 : X.words.U ≃ₗ[k] X.piece 1 :=
  LinearEquiv.ofBijective (X.in1.codRestrict (X.piece 1) X.mem_in1)
    ⟨fun a b h => (X.out1_in1 a).symm.trans
      ((congrArg (fun q : X.piece 1 => X.out1 q.val) h).trans (X.out1_in1 b)), fun q => by
      obtain ⟨a,ha⟩ := X.onto1 q
      exact ⟨a,Subtype.ext ha⟩⟩

def degree2 : X.words.V ≃ₗ[k] X.piece 2 :=
  LinearEquiv.ofBijective (X.in2.codRestrict (X.piece 2) X.mem_in2)
    ⟨fun a b h => (X.out2_in2 a).symm.trans
      ((congrArg (fun q : X.piece 2 => X.out2 q.val) h).trans (X.out2_in2 b)), fun q => by
      obtain ⟨a,ha⟩ := X.onto2 q
      exact ⟨a,Subtype.ext ha⟩⟩

theorem degree0_inv (q : X.piece 0) : X.degree0.symm q = X.out0 q.val := by
  obtain ⟨a,rfl⟩ := X.degree0.surjective q
  rw [LinearEquiv.symm_apply_apply]
  exact (X.out0_i a).symm

theorem degree1_inv (q : X.piece 1) : X.degree1.symm q = X.out1 q.val := by
  obtain ⟨a,rfl⟩ := X.degree1.surjective q
  rw [LinearEquiv.symm_apply_apply]
  exact (X.out1_in1 a).symm

theorem degree2_inv (q : X.piece 2) : X.degree2.symm q = X.out2 q.val := by
  obtain ⟨a,rfl⟩ := X.degree2.surjective q
  rw [LinearEquiv.symm_apply_apply]
  exact (X.out2_in2 a).symm

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

theorem in1_word_assoc (x y : Λ) :
    X.in1 (X.words.word x y) = X.i x * X.hc * X.i y := X.in1_word x y

theorem in2_word_assoc (x a y : Λ) :
    X.in2 (X.words.double x a y) = X.i x * X.hc * (X.i a * X.hc * X.i y) :=
  X.in2_word x a y

theorem d_in1 (u : X.words.U) : X.d (X.in1 u) = X.i (X.words.d₁ u) := by
  refine X.words.span1 (fun v => X.d (X.in1 v) = X.i (X.words.d₁ v)) (by simp) ?_ ?_ u
  · intro x y hx hy
    change X.d (X.in1 (X.words.word x y)) = X.i (X.words.d₁ (X.words.word x y))
    have hx' : x*X.e = x := hx
    rw [X.in1_word, X.d_word_more, word, X.d_i, mul_zero,
      sub_zero, ← map_mul, hx', X.words.d₁_word _ _ hx hy]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, map_add]

theorem d_in2 (u : X.words.V) : X.d (X.in2 u) = X.in1 (X.words.d₂ u) := by
  refine X.words.span2 (fun v => X.d (X.in2 v) = X.in1 (X.words.d₂ v)) (by simp) ?_ ?_ u
  · intro x a y hx ha ha' hy
    change X.d (X.in2 (X.words.double x a y)) = X.in1 (X.words.d₂ (X.words.double x a y))
    have hx' : x*X.e = x := hx
    have h : X.d (X.word (.more a (.atom y))) = X.i (a*y) := by
      rw [← X.in1_word, X.d_in1, X.words.d₁_word _ _ ha' hy]
    rw [X.in2_word, X.d_word_more, hx', h, X.words.d₂_word _ _ _ hx ha ha' hy,
      map_sub, X.in1_word_assoc, X.in1_word_assoc, map_mul, word, word]
    simp only [map_mul, mul_assoc]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, map_add]

theorem degree1_down (u : X.words.U) :
    X.down 0 (X.degree1 u) = X.degree0 (X.words.d₁ u) :=
  Subtype.ext (X.d_in1 u)

theorem degree2_down (u : X.words.V) :
    X.down 1 (X.degree2 u) = X.degree1 (X.words.d₂ u) :=
  Subtype.ext (X.d_in2 u)

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


theorem in1_l (z : Λ) (u : X.words.U) : X.in1 (X.words.l z u) = X.i z * X.in1 u := by
  refine X.words.span1 (fun t => X.in1 (X.words.l z t) = X.i z * X.in1 t) (by simp) ?_ ?_ u
  · intro x y _ _
    rw [X.words.l_word, X.in1_word_assoc, X.in1_word_assoc, map_mul]
    simp only [mul_assoc]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, mul_add]

theorem in1_r (z : Λ) (u : X.words.U) : X.in1 (X.words.r z u) = X.in1 u * X.i z := by
  refine X.words.span1 (fun t => X.in1 (X.words.r z t) = X.in1 t * X.i z) (by simp) ?_ ?_ u
  · intro x y _ _
    rw [X.words.r_word, X.in1_word_assoc, X.in1_word_assoc, map_mul]
    simp only [mul_assoc]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, add_mul]

theorem r₂_double (x a b y : Λ) :
    X.words.r₂ y (X.words.double x a b) = X.words.double x a (b*y) := by
  rw [IdempotentWords.double, X.words.r₂_pure, IdempotentWords.double]
  exact congrArg (fun z => X.words.cutL x ⊗ₜ[k] (X.words.cutC a ⊗ₜ[k] z))
    (Subtype.ext (mul_assoc X.e b y))

theorem in2_l (z : Λ) (u : X.words.V) : X.in2 (X.words.l₂ z u) = X.i z * X.in2 u := by
  refine X.words.span2 (fun t => X.in2 (X.words.l₂ z t) = X.i z * X.in2 t) (by simp) ?_ ?_ u
  · intro x a y _ _ _ _
    rw [X.l₂_double, X.in2_word_assoc, X.in2_word_assoc, map_mul]
    simp only [mul_assoc]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, mul_add]

theorem in2_r (z : Λ) (u : X.words.V) : X.in2 (X.words.r₂ z u) = X.in2 u * X.i z := by
  refine X.words.span2 (fun t => X.in2 (X.words.r₂ z t) = X.in2 t * X.i z) (by simp) ?_ ?_ u
  · intro x a y _ _ _ _
    rw [X.r₂_double, X.in2_word_assoc, X.in2_word_assoc, map_mul]
    simp only [mul_assoc]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, add_mul]

theorem in2_product (u v : X.words.U) :
    X.in2 (X.words.product u v) = X.in1 u * X.in1 v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, LinearMap.add_apply, map_add, hu, hu', map_add, add_mul]
  | tmul x y =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add (X.words.product _), map_add, hv, hv', map_add, mul_add]
    | tmul z w =>
      rw [X.words.product_pure, X.in2_pure, X.in1_pure, X.in1_pure]
      change X.i x.val * (X.hc * (X.i (y.val*z.val) * (X.hc * X.i w.val))) =
        X.i x.val * (X.hc * X.i y.val) * (X.i z.val * (X.hc * X.i w.val))
      simp only [map_mul, mul_assoc]

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

/-- The actual coefficient subalgebra of the adjoined quotient. -/
def even : Subalgebra k X.Q where
  carrier := X.piece 0
  zero_mem' := (X.piece 0).zero_mem
  one_mem' := by
    rw [← map_one X.i]
    exact X.i_mem 1
  add_mem' := (X.piece 0).add_mem
  mul_mem' := X.piece_mul (n := 0) (m := 0)
  algebraMap_mem' r := by
    rw [← X.i.commutes]
    exact X.i_mem _

def evenIncl : Λ →ₐ[k] X.even := X.i.codRestrict X.even X.i_mem

def evenIso : Λ ≃ₐ[k] X.even :=
  AlgEquiv.ofBijective X.evenIncl X.degree0.bijective

theorem evenIso_val (a : Λ) : (X.evenIso a).val = X.i a := rfl

def leftHom (n : ℕ) : X.even →ₗ[k] X.piece n →ₗ[k] X.piece n :=
  LinearMap.mk₂ k (fun a u =>
    (⟨a.val * u.val, X.piece_mul (n := 0) (m := n) a.property u.property⟩ : X.piece n))
    (by intro x y z; exact Subtype.ext (add_mul x.val y.val z.val))
    (by intro r x y; exact Subtype.ext (smul_mul_assoc r x.val y.val))
    (by intro x y z; exact Subtype.ext (mul_add x.val y.val z.val))
    (by intro r x y; exact Subtype.ext (mul_smul_comm r x.val y.val))

def rightHom (n : ℕ) : X.even →ₗ[k] X.piece n →ₗ[k] X.piece n :=
  LinearMap.mk₂ k (fun a u =>
    (⟨u.val * a.val, by
      simpa only [Nat.zero_add] using (X.piece_mul (n := n) (m := 0) u.property a.property)⟩ : X.piece n))
    (by intro x y z; exact Subtype.ext (mul_add z.val x.val y.val))
    (by intro r x y; exact Subtype.ext (mul_smul_comm r y.val x.val))
    (by intro x y z; exact Subtype.ext (add_mul y.val z.val x.val))
    (by intro r x y; exact Subtype.ext (smul_mul_assoc r y.val x.val))

def product11 : X.piece 1 →ₗ[k] X.piece 1 →ₗ[k] X.piece 2 :=
  LinearMap.mk₂ k (fun u v =>
    (⟨u.val * v.val, X.piece_mul (n := 1) (m := 1) u.property v.property⟩ : X.piece 2))
    (by intro x y z; exact Subtype.ext (add_mul x.val y.val z.val))
    (by intro r x y; exact Subtype.ext (smul_mul_assoc r x.val y.val))
    (by intro x y z; exact Subtype.ext (mul_add x.val y.val z.val))
    (by intro r x y; exact Subtype.ext (mul_smul_comm r x.val y.val))

def act : Actions X.even (X.piece 1) where
  L := IdempotentWords.toAction (X.leftHom 1)
  R := IdempotentWords.toAction (X.rightHom 1)
  ll a b u := Subtype.ext (mul_assoc a.val b.val u.val).symm
  rr a b u := Subtype.ext (mul_assoc u.val a.val b.val)
  lr a b u := Subtype.ext (mul_assoc a.val u.val b.val).symm

theorem scalar : BalancedModel.Scalars k X.act where
  left r u := Subtype.ext (Algebra.smul_def r u.val).symm
  right r u := Subtype.ext ((Algebra.commutes r u.val).symm.trans (Algebra.smul_def r u.val).symm)

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


open TwoTerm

def actualD₁ : X.piece 1 →ₗ[k] X.even where
  toFun u := ⟨X.d u.val, X.d_piece (n := 1) u.val u.property⟩
  map_add' a b := Subtype.ext (map_add X.d a.val b.val)
  map_smul' r u := Subtype.ext (map_smul X.d r u.val)

theorem d_mul_even (a : X.even) (u : X.Q) : X.d (a.val*u) = a.val * X.d u := by
  rw [X.leibniz, X.d_piece0 a.val a.property, X.sign_piece (n := 0) a.val a.property,
    zero_mul, zero_add, pow_zero, one_smul]

theorem d_even_mul (u : X.Q) (a : X.even) : X.d (u*a.val) = X.d u * a.val := by
  rw [X.leibniz, X.d_piece0 a.val a.property, mul_zero, add_zero]

theorem d_odd_odd (u v : X.piece 1) : X.d (u.val*v.val) = X.d u.val * v.val - u.val * X.d v.val := by
  have hn : (-1 : k) • u.val = -u.val := neg_one_smul k u.val
  rw [X.leibniz, X.sign_piece (n := 1) u.val u.property, pow_one, hn, X.neg_mul, X.q_sub]

/-- The independently obtained top fragment of the actual graded
dg algebra, using restrictions of its algebra multiplication and d. -/
def actual : Fragment k X.even (X.piece 1) (X.piece 2) where
  act := X.act
  scalar := X.scalar
  d₁ := X.actualD₁
  d₂ := X.down 1
  L₂ := X.leftHom 2
  R₂ := X.rightHom 2
  product := X.product11
  dd v := Subtype.ext (X.d_sq v.val)
  left₁ a u := Subtype.ext (X.d_mul_even a u.val)
  right₁ a u := Subtype.ext (X.d_even_mul u.val a)
  left₂ a u := Subtype.ext (X.d_mul_even a u.val)
  right₂ a u := Subtype.ext (X.d_even_mul u.val a)
  leibniz u v := Subtype.ext (X.d_odd_odd u v)

/-- Identification of the concrete tensor fragment and the actual
top fragment includes the full multiplication and the differential. -/
def toActual : X.words.fragment.Map X.actual where
  even := X.evenIso.toAlgHom
  odd := X.degree1.toLinearMap
  deep := X.degree2.toLinearMap
  chain₁ u := Subtype.ext (X.d_in1 u)
  chain₂ v := Subtype.ext (X.d_in2 v)
  left z u := Subtype.ext (X.in1_l z u)
  right z u := Subtype.ext (X.in1_r z u)
  left₂ z u := Subtype.ext (X.in2_l z u)
  right₂ z u := Subtype.ext (X.in2_r z u)
  product u v := Subtype.ext (X.in2_product u v)

def fromActual : X.actual.Map X.words.fragment where
  even := X.evenIso.symm.toAlgHom
  odd := X.degree1.symm.toLinearMap
  deep := X.degree2.symm.toLinearMap
  chain₁ u := by
    apply X.evenIso.injective
    change X.evenIso (X.words.fragment.d₁ (X.degree1.symm u)) =
      X.evenIso (X.evenIso.symm (X.actual.d₁ u))
    rw [AlgEquiv.apply_symm_apply]
    exact (X.toActual.chain₁ (X.degree1.symm u)).symm.trans
      (congrArg X.actual.d₁ (X.degree1.apply_symm_apply u))
  chain₂ v := by
    apply X.degree1.injective
    change X.degree1 (X.words.fragment.d₂ (X.degree2.symm v)) =
      X.degree1 (X.degree1.symm (X.actual.d₂ v))
    rw [LinearEquiv.apply_symm_apply]
    exact (X.toActual.chain₂ (X.degree2.symm v)).symm.trans
      (congrArg X.actual.d₂ (X.degree2.apply_symm_apply v))
  left a u := by
    apply X.degree1.injective
    change X.degree1 (X.degree1.symm (X.actual.act.L a u)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := X.toActual.left (X.evenIso.symm a) (X.degree1.symm u)
    change _ = X.actual.act.L (X.evenIso (X.evenIso.symm a)) (X.degree1 (X.degree1.symm u)) at h
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  right a u := by
    apply X.degree1.injective
    change X.degree1 (X.degree1.symm (X.actual.act.R a u)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := X.toActual.right (X.evenIso.symm a) (X.degree1.symm u)
    change _ = X.actual.act.R (X.evenIso (X.evenIso.symm a)) (X.degree1 (X.degree1.symm u)) at h
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  left₂ a u := by
    apply X.degree2.injective
    change X.degree2 (X.degree2.symm (X.actual.L₂ a u)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := X.toActual.left₂ (X.evenIso.symm a) (X.degree2.symm u)
    change _ = X.actual.L₂ (X.evenIso (X.evenIso.symm a)) (X.degree2 (X.degree2.symm u)) at h
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  right₂ a u := by
    apply X.degree2.injective
    change X.degree2 (X.degree2.symm (X.actual.R₂ a u)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := X.toActual.right₂ (X.evenIso.symm a) (X.degree2.symm u)
    change _ = X.actual.R₂ (X.evenIso (X.evenIso.symm a)) (X.degree2 (X.degree2.symm u)) at h
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  product u v := by
    apply X.degree2.injective
    change X.degree2 (X.degree2.symm (X.actual.product u v)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := X.toActual.product (X.degree1.symm u) (X.degree1.symm v)
    change _ = X.actual.product (X.degree1 (X.degree1.symm u)) (X.degree1 (X.degree1.symm v)) at h
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


open TwoTerm

theorem from_to : X.fromActual.comp X.toActual = X.words.fragment.identity := by
  apply Fragment.Map.ext
  · exact AlgHom.ext X.evenIso.symm_apply_apply
  · exact LinearMap.ext X.degree1.symm_apply_apply
  · exact LinearMap.ext X.degree2.symm_apply_apply

theorem to_from : X.toActual.comp X.fromActual = X.actual.identity := by
  apply Fragment.Map.ext
  · exact AlgHom.ext X.evenIso.apply_symm_apply
  · exact LinearMap.ext X.degree1.apply_symm_apply
  · exact LinearMap.ext X.degree2.apply_symm_apply

theorem onD_inverse₁ :
    X.fromActual.onD.comp X.toActual.onD = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨u,rfl⟩ := X.words.fragment.π_surjective q
  change X.fromActual.onD (X.toActual.onD (X.words.fragment.π u)) = X.words.fragment.π u
  rw [Fragment.Map.onD_π, Fragment.Map.onD_π]
  exact congrArg X.words.fragment.π (X.degree1.symm_apply_apply u)

theorem onD_inverse₂ :
    X.toActual.onD.comp X.fromActual.onD = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨u,rfl⟩ := X.actual.π_surjective q
  change X.toActual.onD (X.fromActual.onD (X.actual.π u)) = X.actual.π u
  rw [Fragment.Map.onD_π, Fragment.Map.onD_π]
  exact congrArg X.actual.π (X.degree1.apply_symm_apply u)

/-- The boundary quotient of the actual adjoined dga is the balanced
tensor module, with inverse descending the explicit vacuum evaluation. -/
def balancedEquiv : X.words.D ≃ₗ[k] X.actual.D :=
  LinearEquiv.ofLinear X.toActual.onD X.fromActual.onD X.onD_inverse₂ X.onD_inverse₁

theorem balancedEquiv_pure (x : X.words.L) (y : X.words.R) :
    X.balancedEquiv (X.words.π (x ⊗ₜ[k] y)) =
      X.actual.π (X.degree1 (x ⊗ₜ[k] y)) := rfl

theorem balancedEquiv_inv (q : X.piece 1) :
    X.balancedEquiv.symm (X.actual.π q) = X.words.π (X.out1 q.val) :=
  congrArg X.words.π (X.degree1_inv q)

theorem balancedEquiv_bd (u : X.words.D) :
    X.actual.bd (X.balancedEquiv u) = X.evenIso (X.words.bd u) :=
  X.toActual.strict.chain u

theorem balancedEquiv_left (a : Λ) (u : X.words.D) :
    X.balancedEquiv (X.words.fragment.quotientAction.L a u) =
      X.actual.quotientAction.L (X.evenIso a) (X.balancedEquiv u) :=
  X.toActual.strict.left a u

theorem balancedEquiv_right (a : Λ) (u : X.words.D) :
    X.balancedEquiv (X.words.fragment.quotientAction.R a u) =
      X.actual.quotientAction.R (X.evenIso a) (X.balancedEquiv u) :=
  X.toActual.strict.right a u

theorem onH0_inverse₁ :
    X.fromActual.onH0.comp X.toActual.onH0 = AlgHom.id k X.words.fragment.H0 := by
  apply AlgHom.ext
  intro q
  obtain ⟨u,rfl⟩ := X.words.fragment.q_surjective q
  change X.fromActual.onH0 (X.toActual.onH0 (X.words.fragment.q u)) = X.words.fragment.q u
  rw [Fragment.Map.onH0_q, Fragment.Map.onH0_q]
  exact congrArg X.words.fragment.q (X.evenIso.symm_apply_apply u)

theorem onH0_inverse₂ :
    X.toActual.onH0.comp X.fromActual.onH0 = AlgHom.id k X.actual.H0 := by
  apply AlgHom.ext
  intro q
  obtain ⟨u,rfl⟩ := X.actual.q_surjective q
  change X.toActual.onH0 (X.fromActual.onH0 (X.actual.q u)) = X.actual.q u
  rw [Fragment.Map.onH0_q, Fragment.Map.onH0_q]
  exact congrArg X.actual.q (X.evenIso.apply_symm_apply u)

/-- H⁰ comparison is an algebra isomorphism, not only a vector space identity. -/
def cohomology0 : X.words.fragment.H0 ≃ₐ[k] X.actual.H0 :=
  AlgEquiv.ofAlgHom X.toActual.onH0 X.fromActual.onH0 X.onH0_inverse₂ X.onH0_inverse₁

theorem onHminus_inverse₁ :
    X.fromActual.onHminus.comp X.toActual.onHminus = LinearMap.id := by
  apply LinearMap.ext
  intro h
  obtain ⟨u,rfl⟩ := X.words.fragment.class_surjective h
  change X.fromActual.onHminus (X.toActual.onHminus (X.words.fragment.classOf u)) =
    X.words.fragment.classOf u
  rw [Fragment.Map.onHminus_class, Fragment.Map.onHminus_class]
  exact congrArg X.words.fragment.classOf (Subtype.ext (X.degree1.symm_apply_apply u.val))

theorem onHminus_inverse₂ :
    X.toActual.onHminus.comp X.fromActual.onHminus = LinearMap.id := by
  apply LinearMap.ext
  intro h
  obtain ⟨u,rfl⟩ := X.actual.class_surjective h
  change X.toActual.onHminus (X.fromActual.onHminus (X.actual.classOf u)) = X.actual.classOf u
  rw [Fragment.Map.onHminus_class, Fragment.Map.onHminus_class]
  exact congrArg X.actual.classOf (Subtype.ext (X.degree1.apply_symm_apply u.val))

/-- H⁻¹ comparison uses the actual kernels and images on both sides. -/
def cohomologyMinus : X.words.fragment.Hminus ≃ₗ[k] X.actual.Hminus :=
  LinearEquiv.ofLinear X.toActual.onHminus X.fromActual.onHminus
    X.onHminus_inverse₂ X.onHminus_inverse₁

end Data
end HigherReconstruction.HAdjoin
end

#print axioms HigherReconstruction.HAdjoin.Data.representation
#print axioms HigherReconstruction.HAdjoin.Data.vacuum_one
#print axioms HigherReconstruction.HAdjoin.Data.vacuum_two
#print axioms HigherReconstruction.HAdjoin.Data.in1_word
#print axioms HigherReconstruction.HAdjoin.Data.in2_word
#print axioms HigherReconstruction.HAdjoin.Data.degree0
#print axioms HigherReconstruction.HAdjoin.Data.degree1
#print axioms HigherReconstruction.HAdjoin.Data.degree2
#print axioms HigherReconstruction.HAdjoin.Data.degree1_inv
#print axioms HigherReconstruction.HAdjoin.Data.degree2_inv
#print axioms HigherReconstruction.HAdjoin.Data.d_in1
#print axioms HigherReconstruction.HAdjoin.Data.d_in2
#print axioms HigherReconstruction.HAdjoin.Data.in1_l
#print axioms HigherReconstruction.HAdjoin.Data.in1_r
#print axioms HigherReconstruction.HAdjoin.Data.in2_l
#print axioms HigherReconstruction.HAdjoin.Data.in2_r
#print axioms HigherReconstruction.HAdjoin.Data.in2_product
#print axioms HigherReconstruction.HAdjoin.Data.actual
#print axioms HigherReconstruction.HAdjoin.Data.toActual
#print axioms HigherReconstruction.HAdjoin.Data.fromActual
#print axioms HigherReconstruction.HAdjoin.Data.from_to
#print axioms HigherReconstruction.HAdjoin.Data.to_from
#print axioms HigherReconstruction.HAdjoin.Data.balancedEquiv
#print axioms HigherReconstruction.HAdjoin.Data.balancedEquiv_inv
#print axioms HigherReconstruction.HAdjoin.Data.balancedEquiv_bd
#print axioms HigherReconstruction.HAdjoin.Data.balancedEquiv_left
#print axioms HigherReconstruction.HAdjoin.Data.balancedEquiv_right
#print axioms HigherReconstruction.HAdjoin.Data.cohomology0
#print axioms HigherReconstruction.HAdjoin.Data.cohomologyMinus


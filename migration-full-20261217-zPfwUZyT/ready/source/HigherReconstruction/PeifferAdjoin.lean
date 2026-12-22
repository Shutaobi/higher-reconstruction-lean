import HigherReconstruction.PeifferIdempotent
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The ordinary algebra freely adjoining a supported odd generator

Take the actual ring quotient of a free k-algebra, not an axiomatically
identified homogeneous component. The only relations beyond the coefficient
algebra relations are eh = h and he = h. The odd degree is conventionally
−1; natural indices below count occurrences of h.
-/

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

/-- A wrapper around the same idempotent used in PeifferIdempotent. -/
structure Data (k Λ : Type*) [Field k] [Ring Λ] [Algebra k Λ] where
  words : IdempotentWords k Λ

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

abbrev e := X.words.e

abbrev Free (k Λ : Type*) [Field k] := FreeAlgebra k (Option Λ)

def coeff (a : Λ) : Free k Λ := FreeAlgebra.ι k (some a)

def gen : Free k Λ := FreeAlgebra.ι k none

/-- Each pair of sides has the same h-degree. -/
inductive Rel : Free k Λ → Free k Λ → Prop
  | add (a b : Λ) : Rel (coeff (k := k) (a + b)) (coeff a + coeff b)
  | mul (a b : Λ) : Rel (coeff (k := k) (a * b)) (coeff a * coeff b)
  | smul (r : k) (a : Λ) : Rel (coeff (k := k) (r • a)) (r • coeff a)
  | one : Rel (coeff (k := k) (1 : Λ)) 1
  | left : Rel (coeff X.e * gen) gen
  | right : Rel (gen * coeff X.e) gen

abbrev Q := RingQuot X.Rel

def π : Free k Λ →ₐ[k] X.Q := RingQuot.mkAlgHom k X.Rel

theorem π_surjective : Function.Surjective X.π := RingQuot.mkAlgHom_surjective k X.Rel

def hc : X.Q := X.π gen

def iLinear : Λ →ₗ[k] X.Q where
  toFun a := X.π (coeff a)
  map_add' a b := by
    rw [← map_add]
    exact RingQuot.mkAlgHom_rel k (Rel.add (X := X) a b)
  map_smul' r a := by
    rw [RingHom.id_apply, ← map_smul]
    exact RingQuot.mkAlgHom_rel k (Rel.smul (X := X) r a)

def i : Λ →ₐ[k] X.Q :=
  AlgHom.ofLinearMap X.iLinear
    (by exact (RingQuot.mkAlgHom_rel k (Rel.one (X := X))).trans (map_one X.π))
    (by
      intro a b
      change X.π (coeff (a * b)) = X.π (coeff a) * X.π (coeff b)
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel k (Rel.mul (X := X) a b))

theorem eh : X.i X.e * X.hc = X.hc :=
  (map_mul X.π _ _).symm.trans (RingQuot.mkAlgHom_rel k (Rel.left (X := X)))

theorem he : X.hc * X.i X.e = X.hc :=
  (map_mul X.π _ _).symm.trans (RingQuot.mkAlgHom_rel k (Rel.right (X := X)))

variable {B : Type*} [Semiring B] [Algebra k B]

def eval (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t) :
    X.Q →ₐ[k] B :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun a : Option Λ => a.elim t f), by
      intro _ _ h
      cases h with
      | add a b => simp [coeff]
      | mul a b => simp [coeff]
      | smul r a => simp [coeff]
      | one => simp [coeff]
      | left => simpa [coeff, gen] using hl
      | right => simpa [coeff, gen] using hr⟩

theorem eval_i (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t) (x : Λ) :
    X.eval f t hl hr (X.i x) = f x := by
  change X.eval f t hl hr (RingQuot.mkAlgHom k X.Rel (coeff x)) = _
  rw [eval, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

theorem eval_hc (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t) :
    X.eval f t hl hr X.hc = t := by
  change X.eval f t hl hr (RingQuot.mkAlgHom k X.Rel gen) = _
  rw [eval, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

theorem induction {P : X.Q → Prop}
    (scalar : ∀ r : k, P (algebraMap k X.Q r))
    (onCoeff : ∀ a : Λ, P (X.i a)) (onH : P X.hc)
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b))
    (q : X.Q) : P q := by
  obtain ⟨v, rfl⟩ := X.π_surjective q
  refine FreeAlgebra.induction k (Option Λ) (motive := fun s => P (X.π s)) ?_ ?_ ?_ ?_ v
  · intro r
    rw [AlgHom.commutes]
    exact scalar r
  · rintro (_|a)
    · exact onH
    · exact onCoeff a
  · intro a b ha hb
    rw [map_mul]
    exact mul _ _ ha hb
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

theorem hom_ext {f g : X.Q →ₐ[k] B} (hΛ : ∀ a : Λ, f (X.i a) = g (X.i a))
    (hh : f X.hc = g X.hc) : f = g := by
  apply AlgHom.ext
  intro q
  refine X.induction (P := fun z => f z = g z) (fun r => (f.commutes r).trans (g.commutes r).symm) hΛ hh ?_ ?_ q
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro a b ha hb
    simp only [map_mul, ha, hb]

/-- The actual quotient has exactly the stated one-generator algebra universal property. -/
theorem universal (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t) :
    ∃! F : X.Q →ₐ[k] B, (∀ x, F (X.i x) = f x) ∧ F X.hc = t := by
  refine ⟨X.eval f t hl hr, ⟨X.eval_i f t hl hr, X.eval_hc f t hl hr⟩, ?_⟩
  intro F h
  exact X.hom_ext
    (fun a => (h.1 a).trans (X.eval_i f t hl hr a).symm)
    (h.2.trans (X.eval_hc f t hl hr).symm)

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

universe w

/-- Alternating words with n letters h and n+1 letters from Λ. -/

inductive Word (Λ : Type w) : ℕ → Type w
  | atom (a : Λ) : Word Λ 0
  | more {n : ℕ} (a : Λ) (tail : Word Λ n) : Word Λ (n + 1)

namespace Word

variable {Λ : Type*} [Mul Λ] {n m : ℕ}

def left (a : Λ) : Word Λ n → Word Λ n
  | atom x => atom (a*x)
  | more x w => more (a*x) w

def join : {n : ℕ} → Word Λ n → Word Λ m → Word Λ (m+n)
  | _, atom x, w => left x w
  | _, more x v, w => more x (join v w)

end Word

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

def word : {n : ℕ} → Word Λ n → X.Q
  | _, .atom a => X.i a
  | _, .more a w => X.i a * X.hc * word w

theorem word_left (a : Λ) {n : ℕ} (w : Word Λ n) :
    X.word (w.left a) = X.i a * X.word w := by
  cases w with
  | atom x => exact map_mul X.i _ _
  | more x w =>
    simp only [Word.left, word, map_mul, mul_assoc]

theorem word_join {n m : ℕ} (v : Word Λ n) (w : Word Λ m) :
    X.word (v.join w) = X.word v * X.word w := by
  induction v with
  | atom x => exact X.word_left x w
  | more x v ih =>
    rw [Word.join, word, ih, word]
    simp only [mul_assoc]

def piece (n : ℕ) : Submodule k X.Q := Submodule.span k (Set.range (X.word (n := n)))

theorem word_mem {n : ℕ} (w : Word Λ n) : X.word w ∈ X.piece n :=
  Submodule.subset_span ⟨w, rfl⟩

theorem i_mem (a : Λ) : X.i a ∈ X.piece 0 := X.word_mem (.atom a)

theorem h_mem : X.hc ∈ X.piece 1 := by
  simpa only [word, map_one, one_mul, mul_one] using
    X.word_mem (Word.more 1 (Word.atom 1))

theorem piece_mul {n m : ℕ} {a b : X.Q} (ha : a ∈ X.piece n) (hb : b ∈ X.piece m) :
    a * b ∈ X.piece (m+n) := by
  refine Submodule.span_induction (p := fun x _ => x * b ∈ X.piece (m+n)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨v,rfl⟩
    refine Submodule.span_induction (p := fun y _ => X.word v * y ∈ X.piece (m+n))
      ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨w,rfl⟩
      rw [← X.word_join]
      exact X.word_mem _
    · simpa only [mul_zero] using (X.piece (m+n)).zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact (X.piece _).add_mem hx hy
    · intro r x _ hx
      rw [mul_smul_comm]
      exact (X.piece _).smul_mem r hx
  · simpa only [zero_mul] using (X.piece (m+n)).zero_mem
  · intro x y _ _ hx hy
    rw [add_mul]
    exact (X.piece _).add_mem hx hy
  · intro r x _ hx
    rw [smul_mul_assoc]
    exact (X.piece _).smul_mem r hx

/-- Dilating h by a central indeterminate gives an exact coefficient
extractor, valid in any characteristic and over finite fields. -/
def dilate : X.Q →ₐ[k] Polynomial X.Q :=
  X.eval (Polynomial.CAlgHom.comp X.i) (Polynomial.C X.hc * Polynomial.X)
    (by change Polynomial.C (X.i X.e) * (Polynomial.C X.hc * Polynomial.X) = _
        rw [← mul_assoc, ← Polynomial.C_mul, X.eh])
    (by
      change (Polynomial.C X.hc * Polynomial.X) * Polynomial.C (X.i X.e) = _
      rw [mul_assoc, (Polynomial.commute_X _).eq, ← mul_assoc, ← Polynomial.C_mul, X.he])

theorem dilate_i (a : Λ) : X.dilate (X.i a) = Polynomial.C (X.i a) :=
  X.eval_i _ _ _ _ a

theorem dilate_h : X.dilate X.hc = Polynomial.C X.hc * Polynomial.X :=
  X.eval_hc _ _ _ _

theorem dilate_word {n : ℕ} (w : Word Λ n) :
    X.dilate (X.word w) = Polynomial.C (X.word w) * Polynomial.X ^ n := by
  induction w with
  | atom a => rw [word, X.dilate_i, pow_zero, mul_one]
  | @more n a w hw =>
    simp only [word, map_mul, X.dilate_i, X.dilate_h, hw, pow_succ']
    rw [show Polynomial.C (X.i a) * (Polynomial.C X.hc * Polynomial.X) *
        (Polynomial.C (X.word w) * Polynomial.X ^ n) =
          Polynomial.C (X.i a) * Polynomial.C X.hc *
          (Polynomial.X * Polynomial.C (X.word w)) * Polynomial.X ^ n by simp only [mul_assoc]]
    rw [(Polynomial.commute_X _).eq]
    simp only [mul_assoc]

def coeffAt (n : ℕ) : X.Q →ₗ[k] X.Q where
  toFun a := (X.dilate a).coeff n
  map_add' a b := by rw [map_add, Polynomial.coeff_add]
  map_smul' r a := by rw [map_smul, Polynomial.coeff_smul, RingHom.id_apply]

theorem coeffAt_word (n : ℕ) {m : ℕ} (w : Word Λ m) :
    X.coeffAt n (X.word w) = if m = n then X.word w else 0 := by
  change (X.dilate (X.word w)).coeff n = _
  rw [X.dilate_word, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]

theorem coeffAt_piece (n : ℕ) {m : ℕ} (q : X.Q) (hq : q ∈ X.piece m) :
    X.coeffAt n q = if m = n then q else 0 := by
  refine Submodule.span_induction (p := fun q _ => X.coeffAt n q = if m = n then q else 0)
    ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨w,rfl⟩
    exact X.coeffAt_word n w
  · intro u v _ _ hu hv
    rw [map_add, hu, hv]
    split <;> simp_all
  · intro r u _ hu
    rw [map_smul, hu]
    split <;> simp_all

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


theorem piece_indep : iSupIndep X.piece := by
  rw [iSupIndep_def]
  intro n
  apply Submodule.disjoint_def.mpr
  intro z hn hz
  have hk : (⨆ j, ⨆ (_ : j ≠ n), X.piece j) ≤ LinearMap.ker (X.coeffAt n) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj q hq
    exact (X.coeffAt_piece n q hq).trans (if_neg hj)
  exact ((X.coeffAt_piece n z hn).trans (if_pos rfl)).symm.trans (hk hz)

theorem piece_span : (⨆ n, X.piece n) = ⊤ := by
  rw [Submodule.eq_top_iff']
  let W := ⋃ n, Set.range (X.word (n := n))
  have hw : Submodule.span k W = ⨆ n, X.piece n := Submodule.span_iUnion _
  rw [← hw]
  refine X.induction (P := fun x => x ∈ Submodule.span k W) ?_ ?_ ?_ ?_ ?_
  · intro r
    rw [← X.i.commutes]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, Word.atom (algebraMap k Λ r), rfl⟩)
  · intro a
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, Word.atom a, rfl⟩)
  · apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨1, Word.more 1 (Word.atom 1), by simp [word]⟩
  · exact fun a b => (Submodule.span k W).add_mem
  · intro a b ha hb
    refine Submodule.span_induction (p := fun x _ => x * b ∈ Submodule.span k W) ?_ ?_ ?_ ?_ ha
    · intro x hx
      obtain ⟨n,v,rfl⟩ := Set.mem_iUnion.mp hx
      refine Submodule.span_induction (p := fun y _ => X.word v * y ∈ Submodule.span k W)
        ?_ ?_ ?_ ?_ hb
      · intro y hy
        obtain ⟨m,w,rfl⟩ := Set.mem_iUnion.mp hy
        rw [← X.word_join]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨m+n, v.join w, rfl⟩)
      · simpa only [mul_zero] using (Submodule.span k W).zero_mem
      · intro x y _ _ hx hy
        rw [mul_add]
        exact (Submodule.span k W).add_mem hx hy
      · intro r x _ hx
        rw [mul_smul_comm]
        exact (Submodule.span k W).smul_mem r hx
    · simpa only [zero_mul] using (Submodule.span k W).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (Submodule.span k W).add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]
      exact (Submodule.span k W).smul_mem r hx

/-- All negative degrees and degree zero, with an actual direct decomposition. -/
theorem internal : DirectSum.IsInternal X.piece :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top X.piece_indep X.piece_span

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Triangular

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def endomorphism (a b c : A) : Module.End k (A × A) :=
  (((LinearMap.mul k A a).comp (LinearMap.fst k A A)) +
    ((LinearMap.mul k A b).comp (LinearMap.snd k A A))).prod
    ((LinearMap.mul k A c).comp (LinearMap.snd k A A))

theorem apply_eq (a b c : A) (z : A × A) :
    endomorphism (k := k) a b c z = (a*z.1 + b*z.2, c*z.2) := rfl

theorem ext_bottom (a b c : A) :
    (endomorphism (k := k) a b c (0, 1)).1 = b := by
  simp only [apply_eq, mul_zero, mul_one, zero_add]

theorem add (a b c x y z : A) :
    endomorphism (k := k) a b c + endomorphism x y z = endomorphism (a+x) (b+y) (c+z) := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.add_apply, apply_eq, apply_eq, apply_eq]
  apply Prod.ext
  · simp only [Prod.fst_add, add_mul]
    abel
  · simp only [Prod.snd_add, add_mul]

theorem smul (r : k) (a b c : A) :
    r • endomorphism (k := k) a b c = endomorphism (r • a) (r • b) (r • c) := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply, apply_eq, apply_eq]
  apply Prod.ext
  · change r • (a*p.1 + b*p.2) = (r • a)*p.1 + (r • b)*p.2
    rw [smul_add, smul_mul_assoc, smul_mul_assoc]
  · exact (smul_mul_assoc r c p.2).symm

theorem mul (a b c x y z : A) :
    endomorphism (k := k) a b c * endomorphism x y z =
      endomorphism (a*x) (a*y+b*z) (c*z) := by
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, apply_eq, mul_add, add_mul, mul_assoc, add_assoc]

theorem one : endomorphism (k := k) (1 : A) 0 1 = 1 := by
  apply LinearMap.ext
  intro p
  simp only [apply_eq, one_mul, zero_mul, add_zero, Module.End.one_apply, Prod.eta]

def diag : A →ₐ[k] Module.End k (A × A) :=
  AlgHom.ofLinearMap
    { toFun := fun a => endomorphism a 0 a
      map_add' a b := by rw [add, zero_add]
      map_smul' r a := by rw [RingHom.id_apply, smul, smul_zero] }
    one
    (by
      intro a b
      change endomorphism (a*b) 0 (a*b) = endomorphism a 0 a * endomorphism b 0 b
      rw [mul, mul_zero, zero_mul, add_zero])

theorem diag_eq (a : A) : diag (k := k) a = endomorphism a 0 a := rfl

end Triangular
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

theorem mul_neg (a b : X.Q) : a * -b = -(a*b) := _root_.mul_neg a b

theorem neg_mul (a b : X.Q) : -a * b = -(a*b) := _root_.neg_mul a b

theorem neg_add_cancel (a : X.Q) : a + -a = 0 := add_neg_cancel a

/-- Parity changes the sign of h and fixes Λ. -/
def sign : X.Q →ₐ[k] X.Q :=
  X.eval X.i (-X.hc)
    (by rw [X.mul_neg, X.eh]) (by rw [X.neg_mul, X.he])

theorem sign_i (a : Λ) : X.sign (X.i a) = X.i a := X.eval_i _ _ _ _ a

theorem sign_h : X.sign X.hc = -X.hc := X.eval_hc _ _ _ _

theorem sign_word {n : ℕ} (w : Word Λ n) :
    X.sign (X.word w) = (-1 : k)^n • X.word w := by
  induction w with
  | atom a => simp [word, sign_i]
  | @more n a w hw =>
    rw [word, map_mul, map_mul, X.sign_i, X.sign_h, hw, mul_smul_comm, X.mul_neg, X.neg_mul, pow_succ']
    exact (smul_neg ((-1 : k)^n) (X.i a * X.hc * X.word w)).trans
      ((neg_one_smul k ((-1 : k)^n • (X.i a * X.hc * X.word w))).symm.trans (smul_smul _ _ _))

theorem sign_piece {n : ℕ} (q : X.Q) (hq : q ∈ X.piece n) :
    X.sign q = (-1 : k)^n • q := by
  refine Submodule.span_induction (p := fun q _ => X.sign q = (-1 : k)^n • q)
    ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨w,rfl⟩
    exact X.sign_word w
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, smul_add]
  · intro r a _ ha
    rw [map_smul, ha, smul_comm]

def triangularRep : X.Q →ₐ[k] Module.End k (X.Q × X.Q) :=
  X.eval (Triangular.diag.comp X.i) (Triangular.endomorphism (-X.hc) (X.i X.e) X.hc)
    (by
      change Triangular.diag (X.i X.e) * _ = _
      rw [Triangular.diag_eq, Triangular.mul, X.mul_neg, X.eh, zero_mul, add_zero,
        ← map_mul, X.words.he])
    (by
      change _ * Triangular.diag (X.i X.e) = _
      rw [Triangular.diag_eq, Triangular.mul, X.neg_mul, X.he, mul_zero, zero_add,
        ← map_mul, X.words.he])

theorem triangularRep_i (a : Λ) :
    X.triangularRep (X.i a) = Triangular.endomorphism (X.i a) 0 (X.i a) :=
  X.eval_i _ _ _ _ a

theorem triangularRep_h :
    X.triangularRep X.hc = Triangular.endomorphism (-X.hc) (X.i X.e) X.hc :=
  X.eval_hc _ _ _ _

/-- Extract the off-diagonal entry of the representation. This builds
a differential on the actual relation quotient. -/
def d : X.Q →ₗ[k] X.Q :=
  (LinearMap.fst k X.Q X.Q).comp
    ((LinearMap.applyₗ (0,1)).comp X.triangularRep.toLinearMap)

theorem d_at (q : X.Q) : X.d q = (X.triangularRep q (0,1)).1 := rfl

theorem tri_shape (q : X.Q) :
    X.triangularRep q = Triangular.endomorphism (X.sign q) (X.d q) q := by
  have tri : ∃ b, X.triangularRep q = Triangular.endomorphism (X.sign q) b q := by
    refine X.induction (P := fun t => ∃ b, X.triangularRep t =
      Triangular.endomorphism (X.sign t) b t) ?_ ?_ ?_ ?_ ?_ q
    · intro r
      rw [← X.i.commutes, X.triangularRep_i, X.sign_i]
      exact ⟨0, rfl⟩
    · intro a
      rw [X.triangularRep_i, X.sign_i]
      exact ⟨0, rfl⟩
    · exact ⟨X.i X.e, X.triangularRep_h.trans (by rw [X.sign_h])⟩
    · rintro a b ⟨c,hc⟩ ⟨z,hz⟩
      rw [map_add, hc, hz, Triangular.add, map_add]
      exact ⟨c+z, rfl⟩
    · rintro a b ⟨c,hc⟩ ⟨z,hz⟩
      rw [map_mul, hc, hz, Triangular.mul, map_mul]
      exact ⟨X.sign a*z+c*b, rfl⟩
  obtain ⟨b, hb⟩ := tri
  have hd : X.d q = b := by rw [X.d_at, hb, Triangular.ext_bottom]
  rw [hd, hb]

theorem d_i (a : Λ) : X.d (X.i a) = 0 := by
  rw [X.d_at, X.triangularRep_i, Triangular.ext_bottom]

theorem d_h : X.d X.hc = X.i X.e := by
  rw [X.d_at, X.triangularRep_h, Triangular.ext_bottom]

theorem leibniz (a b : X.Q) : X.d (a*b) = X.d a * b + X.sign a * X.d b := by
  rw [X.d_at, map_mul, X.tri_shape a, X.tri_shape b, Triangular.mul, Triangular.ext_bottom, add_comm]

theorem d_sign (q : X.Q) : X.d (X.sign q) = -X.sign (X.d q) := by
  refine X.induction (P := fun t => X.d (X.sign t) = -X.sign (X.d t)) ?_ ?_ ?_ ?_ ?_ q
  · intro r
    rw [← X.i.commutes, X.sign_i, X.d_i, map_zero, neg_zero]
  · intro a
    rw [X.sign_i, X.d_i, map_zero, neg_zero]
  · change X.d (X.sign X.hc) = -X.sign (X.d X.hc)
    rw [X.sign_h, map_neg, X.d_h, X.sign_i]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
  · intro a b ha hb
    rw [map_mul, X.leibniz, ha, hb, X.leibniz, map_add, map_mul, map_mul, neg_add,
      X.mul_neg, X.neg_mul]

theorem d_sq (q : X.Q) : X.d (X.d q) = 0 := by
  refine X.induction (P := fun t => X.d (X.d t) = 0) ?_ ?_ ?_ ?_ ?_ q
  · intro r
    rw [← X.i.commutes, X.d_i, map_zero]
  · intro a
    rw [X.d_i, map_zero]
  · change X.d (X.d X.hc) = 0
    rw [X.d_h, X.d_i]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]
  · intro a b ha hb
    rw [X.leibniz, map_add, X.leibniz, X.leibniz, ha, hb, X.d_sign]
    simp only [zero_mul, zero_add, mul_zero, add_zero, X.neg_mul, X.neg_add_cancel]

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


theorem q_sub (a b : X.Q) : a - b = a + -b := sub_eq_add_neg a b

theorem d_word_more (a : Λ) {n : ℕ} (w : Word Λ n) :
    X.d (X.word (.more a w)) =
      X.i (a * X.e) * X.word w - (X.i a * X.hc * X.d (X.word w)) := by
  rw [word, X.leibniz, X.leibniz, X.d_i, zero_mul, zero_add, X.sign_i, X.d_h, map_mul,
    X.sign_i, X.sign_h, X.mul_neg, X.neg_mul, map_mul, X.q_sub]

set_option maxHeartbeats 800000 in
theorem d_word_piece {n : ℕ} (w : Word Λ n) : X.d (X.word w) ∈ X.piece (n-1) := by
  induction w with
  | atom a => rw [word, X.d_i]; exact (X.piece _).zero_mem
  | @more n a w hw =>
    rw [X.d_word_more]
    have h₁ : X.i (a * X.e) * X.word w ∈ X.piece n := by
      simpa only [Nat.add_zero] using X.piece_mul (X.i_mem _) (X.word_mem w)
    have h₂ : X.i a * X.hc * X.d (X.word w) ∈ X.piece n := by
      cases n with
      | zero =>
        cases w with
        | atom b => rw [word, X.d_i, mul_zero]; exact (X.piece _).zero_mem
      | succ j =>
        have hh : X.i a * X.hc ∈ X.piece 1 := X.piece_mul (n := 0) (m := 1) (X.i_mem a) X.h_mem
        exact X.piece_mul (n := 1) (m := j) hh hw
    exact (X.piece n).sub_mem h₁ h₂

theorem d_piece {n : ℕ} (q : X.Q) (hq : q ∈ X.piece n) :
    X.d q ∈ X.piece (n-1) := by
  refine Submodule.span_induction (p := fun q _ => X.d q ∈ X.piece (n-1))
    ?_ (by simpa only [map_zero] using (X.piece (n-1)).zero_mem) ?_ ?_ hq
  · rintro _ ⟨w,rfl⟩
    exact X.d_word_piece w
  · intro a b _ _ ha hb
    rw [map_add]
    exact (X.piece _).add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact (X.piece _).smul_mem _ ha

theorem d_piece0 (q : X.Q) (hq : q ∈ X.piece 0) : X.d q = 0 := by
  refine Submodule.span_induction (p := fun q _ => X.d q = 0) ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨w,rfl⟩
    cases w with
    | atom a => exact X.d_i a
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, zero_add]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

theorem graded_leibniz {n : ℕ} (a b : X.Q) (ha : a ∈ X.piece n) :
    X.d (a*b) = X.d a * b + (-1 : k)^n • (a * X.d b) := by
  rw [X.leibniz, X.sign_piece a ha, smul_mul_assoc]

set_option maxHeartbeats 800000 in
/-- The differential restricted from weight n+1 to n. -/
def down (n : ℕ) : X.piece (n+1) →ₗ[k] X.piece n :=
  (X.d.comp (X.piece (n+1)).subtype).codRestrict (X.piece n)
    (fun z => X.d_piece (n := n+1) z.val z.property)

theorem down_sq (n : ℕ) (z : X.piece (n+2)) : X.down n (X.down (n+1) z) = 0 :=
  Subtype.ext (X.d_sq z.val)

/-- Given a dg-compatible value of h, the universal graded algebra
map commutes with parity and the differential. Targets need not be
connective; the hypotheses record only these dg laws. -/
theorem dg_eval {B : Type*} [Ring B] [Algebra k B]
    (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t)
    (s : B →ₐ[k] B) (dB : B →ₗ[k] B)
    (law : ∀ a b, dB (a*b) = dB a * b + s a * dB b)
    (f_s : ∀ a, s (f a) = f a) (t_s : s t = -t)
    (f_d : ∀ a, dB (f a) = 0) (t_d : dB t = f X.e) :
    ∀ q, s (X.eval f t hl hr q) = X.eval f t hl hr (X.sign q) ∧
      dB (X.eval f t hl hr q) = X.eval f t hl hr (X.d q) := by
  let g := X.eval f t hl hr
  have hi (a : Λ) : g (X.i a) = f a := X.eval_i _ _ _ _ _
  have hh : g X.hc = t := X.eval_hc _ _ _ _
  have hSign : ∀ q, s (g q) = g (X.sign q) := by
    have h : s.comp g = g.comp X.sign := by
      apply X.hom_ext
      · intro a
        change s (g (X.i a)) = g (X.sign (X.i a))
        rw [hi, X.sign_i, hi, f_s]
      · change s (g X.hc) = g (X.sign X.hc)
        rw [hh, X.sign_h, map_neg, hh, t_s]
    exact fun q => DFunLike.congr_fun h q
  intro q
  refine ⟨hSign q, ?_⟩
  change dB (g q) = g (X.d q)
  have hCoeff (a : Λ) : dB (g (X.i a)) = g (X.d (X.i a)) := by
    rw [hi, X.d_i, map_zero, f_d]
  refine X.induction (P := fun z => dB (g z) = g (X.d z))
    (fun r => by rw [← X.i.commutes]; exact hCoeff _) hCoeff ?_ ?_ ?_ q
  · change dB (g X.hc) = g (X.d X.hc)
    rw [hh, X.d_h, hi, t_d]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add]
  · intro a b ha hb
    rw [map_mul, law, ha, hb, X.leibniz, map_add, map_mul, map_mul, hSign]

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


variable {B : Type*} [Ring B] [Algebra k B]
  (f : Λ →ₐ[k] B) (t : B) (hl : f X.e * t = t) (hr : t * f X.e = t)
  (P : ℕ → Submodule k B)
  (mulP : ∀ {m n : ℕ} {a b : B}, a ∈ P m → b ∈ P n → a * b ∈ P (n+m))
  (fP : ∀ a : Λ, f a ∈ P 0) (tP : t ∈ P 1)

include mulP fP tP in
theorem eval_word_mem {n : ℕ} (w : Word Λ n) : X.eval f t hl hr (X.word w) ∈ P n := by
  induction w with
  | atom a =>
    rw [word, X.eval_i]
    exact fP a
  | more a w hw =>
    rw [word, map_mul, map_mul, X.eval_i, X.eval_hc]
    have h : f a * t ∈ P 1 := mulP (fP a) tP
    exact mulP h hw

include mulP fP tP in
/-- If the generator assignments are homogeneous then the actual universal
map is homogeneous in every degree, not just the first three. -/
theorem eval_homogeneous {n : ℕ} {q : X.Q} (hq : q ∈ X.piece n) :
    X.eval f t hl hr q ∈ P n := by
  refine Submodule.span_induction (p := fun a _ => X.eval f t hl hr a ∈ P n)
    ?_ (by simpa only [map_zero] using (P n).zero_mem) ?_ ?_ hq
  · rintro _ ⟨w,rfl⟩
    exact X.eval_word_mem f t hl hr P mulP fP tP w
  · intro a b _ _ ha hb
    rw [map_add]
    exact (P n).add_mem ha hb
  · intro r q _ hq
    rw [map_smul]
    exact (P n).smul_mem r hq

include mulP fP tP hl hr in
/-- Universal property in the strict nonpositively graded dg setting:
existence, uniqueness, homogeneous degree preservation and the differential
are simultaneous consequences of the free-algebra quotient. -/
theorem graded_dg_universal (s : B →ₐ[k] B) (dB : B →ₗ[k] B)
    (law : ∀ a b, dB (a*b) = dB a * b + s a * dB b)
    (f_s : ∀ a, s (f a) = f a) (t_s : s t = -t)
    (f_d : ∀ a, dB (f a) = 0) (t_d : dB t = f X.e) :
    ∃! g : X.Q →ₐ[k] B,
      ((∀ a, g (X.i a) = f a) ∧ g X.hc = t) ∧
      (∀ n q, q ∈ X.piece n → g q ∈ P n) ∧
      (∀ q, s (g q) = g (X.sign q) ∧ dB (g q) = g (X.d q)) := by
  refine ⟨X.eval f t hl hr, ?_, ?_⟩
  · exact ⟨⟨X.eval_i f t hl hr, X.eval_hc f t hl hr⟩,
      fun _ _ hq => X.eval_homogeneous f t hl hr P mulP fP tP hq,
      X.dg_eval f t hl hr s dB law f_s t_s f_d t_d⟩
  · intro g h
    exact X.hom_ext (fun a => (h.1.1 a).trans (X.eval_i f t hl hr a).symm)
      (h.1.2.trans (X.eval_hc f t hl hr).symm)

end Data
end HigherReconstruction.HAdjoin
end

#print axioms HigherReconstruction.HAdjoin.Data.universal
#print axioms HigherReconstruction.HAdjoin.Data.word_join
#print axioms HigherReconstruction.HAdjoin.Data.piece_mul
#print axioms HigherReconstruction.HAdjoin.Data.dilate_word
#print axioms HigherReconstruction.HAdjoin.Data.coeffAt_piece
#print axioms HigherReconstruction.HAdjoin.Data.piece_indep
#print axioms HigherReconstruction.HAdjoin.Data.piece_span
#print axioms HigherReconstruction.HAdjoin.Data.internal
#print axioms HigherReconstruction.HAdjoin.Data.sign_piece
#print axioms HigherReconstruction.HAdjoin.Data.tri_shape
#print axioms HigherReconstruction.HAdjoin.Data.d_h
#print axioms HigherReconstruction.HAdjoin.Data.leibniz
#print axioms HigherReconstruction.HAdjoin.Data.d_sign
#print axioms HigherReconstruction.HAdjoin.Data.d_sq
#print axioms HigherReconstruction.HAdjoin.Data.d_piece
#print axioms HigherReconstruction.HAdjoin.Data.d_piece0
#print axioms HigherReconstruction.HAdjoin.Data.graded_leibniz
#print axioms HigherReconstruction.HAdjoin.Data.down_sq
#print axioms HigherReconstruction.HAdjoin.Data.dg_eval
#print axioms HigherReconstruction.HAdjoin.Data.eval_homogeneous
#print axioms HigherReconstruction.HAdjoin.Data.graded_dg_universal


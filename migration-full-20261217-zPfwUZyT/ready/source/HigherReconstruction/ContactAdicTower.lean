import HigherReconstruction.ContactFormalNatural
import Mathlib.RingTheory.AdicCompletion.Basic

/-! Assemble compatible residue classes and actual ring automorphisms
using precisely adic completeness. No stabilization of arbitrary lifts
or assumed coordinate substitution is required. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Adic
open Ideal

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (I : Ideal A)

abbrev Quot (n : ℕ) := A ⧸ I^n

def cut (n : ℕ) : A →ₐ[k] Quot I n := Ideal.Quotient.mkₐ k (I^n)

def drop {m n : ℕ} (h : m ≤ n) : Quot I n →ₐ[k] Quot I m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)

@[simp] theorem drop_cut {m n : ℕ} (h : m ≤ n) (x : A) :
    drop (k:=k) I h (cut (k:=k) I n x) = cut (k:=k) I m x := rfl

def Coherent (a : ∀ n, Quot I n) : Prop :=
  ∀ m n (h : m ≤ n), drop (k:=k) I h (a n) = a m

variable [IsAdicComplete I A]

theorem cut_separates {x y : A} (h : ∀ n, cut (k:=k) I n x = cut (k:=k) I n y) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
  intro n
  rw [SModEq.sub_mem]
  simpa only [Algebra.id.smul_eq_mul, Ideal.mul_top] using (Ideal.Quotient.eq.mp (h n))

theorem coherent_has_lift (a : ∀ n, Quot I n) (ha : Coherent (k:=k) I a) :
    ∃ x : A, ∀ n, cut (k:=k) I n x = a n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (a n)
  have hf' (n : ℕ) : cut (k:=k) I n (f n) = a n := hf n
  have cauchy {m n : ℕ} (h : m ≤ n) :
      f m ≡ f n [SMOD (I^m • (⊤ : Submodule A A))] := by
    rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top]
    apply Ideal.Quotient.eq.mp
    change cut (k:=k) I m (f m) = cut (k:=k) I m (f n)
    rw [← drop_cut (k:=k) I h (f n), hf' m, hf' n, ha m n h]
  obtain ⟨x,hx⟩ := IsPrecomplete.prec (I:=I) (M:=A) inferInstance @cauchy
  refine ⟨x,fun n => ?_⟩
  rw [← hf' n]
  symm
  apply Ideal.Quotient.eq.mpr
  simpa only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top] using hx n

def lift (a : ∀ n, Quot I n) (ha : Coherent (k:=k) I a) : A :=
  Classical.choose (coherent_has_lift I a ha)

@[simp] theorem cut_lift (a : ∀ n, Quot I n) (ha : Coherent (k:=k) I a) (n : ℕ) :
    cut (k:=k) I n (lift I a ha) = a n :=
  Classical.choose_spec (coherent_has_lift I a ha) n

structure Tower where
  levels : ∀ n, Quot I n ≃ₐ[k] Quot I n
  natural : ∀ m n (h : m ≤ n) x,
    drop (k:=k) I h (levels n x) = levels m (drop (k:=k) I h x)

namespace Tower
variable {I} (T : Tower (k:=k) I)

def inverse : Tower (k:=k) I where
  levels n := (T.levels n).symm
  natural m n h x := (T.levels m).injective (by
    rw [AlgEquiv.apply_symm_apply, ← T.natural, AlgEquiv.apply_symm_apply])

def assembleFun (x : A) : A :=
  lift I (fun n => T.levels n (cut (k:=k) I n x)) (fun m n h => by rw [T.natural, drop_cut])

@[simp] theorem assemble_cut (x : A) (n : ℕ) :
    cut (k:=k) I n (T.assembleFun x) = T.levels n (cut (k:=k) I n x) :=
  cut_lift I _ _ n

def asHom : A →ₐ[k] A where
  toFun := T.assembleFun
  map_one' := cut_separates (k:=k) I (by intro n; simp)
  map_zero' := cut_separates (k:=k) I (by intro n; simp)
  map_mul' x y := cut_separates (k:=k) I (by intro n; simp)
  map_add' x y := cut_separates (k:=k) I (by intro n; simp)
  commutes' a := cut_separates (k:=k) I (by intro n; simp)

def assemble : A ≃ₐ[k] A where
  __ := T.asHom
  invFun := T.inverse.assembleFun
  left_inv x := cut_separates (k:=k) I (by
    intro n
    change cut (k:=k) I n (T.inverse.assembleFun (T.assembleFun x)) = _
    rw [assemble_cut, assemble_cut]
    exact AlgEquiv.symm_apply_apply _ _)
  right_inv x := cut_separates (k:=k) I (by
    intro n
    change cut (k:=k) I n (T.assembleFun (T.inverse.assembleFun x)) = _
    rw [assemble_cut, assemble_cut]
    exact AlgEquiv.apply_symm_apply _ _)

theorem assemble_spec (x : A) (n : ℕ) :
    cut (k:=k) I n (T.assemble x) = T.levels n (cut (k:=k) I n x) :=
  T.assemble_cut x n

end Tower
#print axioms coherent_has_lift
#print axioms Tower.assemble_spec
end HigherReconstruction.ContactFormal.Adic

import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import Mathlib.Algebra.DirectSum.Module

/-!
# Graded words of the first free dg quotient

Words carry only the native bounded Hom pieces and formal degree -1
contractions indexed by the objects to be killed. This file constructs
the graded carrier and its length-zero differential/composition laws,
not the differential or concatenation on positive-length words.
The base is the field k, not the coefficient ring R.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh
open CategoryTheory

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private noncomputable def homBlock (A B : BoundedCoh R) (q : ℤ) : ModuleCat.{u+1} k := by
  letI : Module k (Homogeneous A B q) := Module.compHom (Homogeneous A B q) (algebraMap k R)
  exact ModuleCat.of k (ULift.{u+1,u} (Homogeneous A B q))

/-- Degree-q words with exactly n formal contractions. On appending
the outer f and a contraction at X, deg f is q+1 minus the tail degree. -/
def block (K : BoundedCoh R → Prop) (A : BoundedCoh R) :
    ℕ → BoundedCoh R → ℤ → ModuleCat.{u+1} k
  | 0, B, q => homBlock k A B q
  | n+1, B, q =>
      ModuleCat.of k (⨁ x : {X : BoundedCoh R // K X} × ℤ,
        (homBlock k x.1.val B (q+1-x.2)) ⊗[k] (block K A n x.1.val x.2))

/-- The direct sum over contraction count, with no completion. -/
abbrev Word (K : BoundedCoh R → Prop) (A B : BoundedCoh R) (q : ℤ) :=
  ⨁ n : ℕ, ((block k K A n B q) : Type (u+1))

variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

def zeroWord {q : ℤ} (f : Homogeneous A B q) : Word k K A B q :=
  DirectSum.lof k ℕ (fun n => (block k K A n B q : Type (u+1))) 0 (ULift.up f)

theorem zeroWord_add {q : ℤ} (f g : Homogeneous A B q) :
    zeroWord k K (f+g) = zeroWord k K f + zeroWord k K g := by
  exact map_add (DirectSum.lof k ℕ (fun n => (block k K A n B q : Type (u+1))) 0)
    (ULift.up f) (ULift.up g)

theorem zeroWord_delta_square (q : ℤ) (f : Homogeneous A B q) :
    zeroWord k K (delta (q+1) (delta q f)) = zeroWord k K 0 :=
  congrArg (zeroWord k K) (delta_square q f)

/-- Differential of the composite of two zero-word representatives.
This is the forced rule for the length-zero summand of the full
quotient differential; no assertion about positive lengths is used. -/
theorem zeroWord_delta_compose {p q : ℤ} (g : Homogeneous B C q) (f : Homogeneous A B p) :
    zeroWord k K (delta (p+q) (compose g f)) =
      zeroWord k K (regrade (show p+(q+1) = (p+q)+1 by omega) (compose (delta q g) f)) +
        zeroWord k K (degreeSign R q • regrade
          (show (p+1)+q = (p+q)+1 by omega) (compose g (delta p f))) := by
  rw [delta_compose, zeroWord_add]

open SYStalk.StalkBounded in
theorem ordinary_zeroWord_comp {M N T : Coh R}
    (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) :
    zeroWord k K (ordinary (g.comp f)).val =
      zeroWord k K (compose (ordinary g).val (ordinary f).val) :=
  congrArg (zeroWord k K) (ordinary_comp f g)

open SYStalk.StalkBounded in
theorem ordinary_zeroWord_closed {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    zeroWord k K (delta 0 (ordinary f).val) = zeroWord k K 0 :=
  congrArg (zeroWord k K) (ordinary f).property

#print axioms zeroWord_add
#print axioms zeroWord_delta_square
#print axioms zeroWord_delta_compose
#print axioms ordinary_zeroWord_comp
#print axioms ordinary_zeroWord_closed

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

import HigherReconstruction.CompletedPathProduct
import Mathlib.Algebra.Algebra.Basic

/-!
# Completed paths on the doubled D₅ diagram

Vertices 1,2,3,+,− are indexed by 0,1,2,3,4 respectively.
Multiplication is in traversal order. The empty paths are separate
basis vectors. The underlying product contains *infinite* series.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

abbrev V := Fin 5

inductive Edge
  | u₁ | u₂ | plus | minus | v₁ | v₂ | qplus | qminus
  deriving DecidableEq

open Edge

def src : Edge → V
  | u₁ => 0 | u₂ => 1 | plus => 2 | minus => 2
  | v₁ => 1 | v₂ => 2 | qplus => 3 | qminus => 4

def rev : Edge → Edge
  | u₁ => v₁ | u₂ => v₂ | plus => qplus | minus => qminus
  | v₁ => u₁ | v₂ => u₂ | qplus => plus | qminus => minus

theorem rev_rev (a : Edge) : rev (rev a) = a := by cases a <;> rfl

def D : GradedQuiver V Edge := ⟨src,src ∘ rev,fun _ => 0⟩

variable (R : Type*) [CommRing R]

def Paths := ↥(coeffs D R)

instance : AddCommGroup (Paths R) := inferInstanceAs (AddCommGroup ↥(coeffs D R))

instance : Module R (Paths R) := inferInstanceAs (Module R ↥(coeffs D R))

instance : Ring (Paths R) where
  __ := inferInstanceAs (AddCommGroup (Paths R))
  mul x y := ⟨CompletedPathProduct.mul D x.val y.val,
    CompletedPathProduct.mul_valid D x.property y.property⟩
  one := ⟨CompletedPathProduct.unit,CompletedPathProduct.unit_valid D⟩
  mul_assoc x y z := Subtype.ext (CompletedPathProduct.mul_assoc D x.val y.val z.val)
  zero_mul x := Subtype.ext (CompletedPathProduct.zero_mul_path D x.val)
  mul_zero x := Subtype.ext (CompletedPathProduct.mul_zero_path D x.val)
  one_mul x := Subtype.ext (CompletedPathProduct.unit_mul D x.val)
  mul_one x := Subtype.ext (CompletedPathProduct.mul_unit D x.val)
  left_distrib x y z := Subtype.ext (CompletedPathProduct.mul_add D x.val y.val z.val)
  right_distrib x y z := Subtype.ext (CompletedPathProduct.add_mul D x.val y.val z.val)

variable {R}

def coeff (v : V) (s : List Edge) : Paths R →ₗ[R] R where
  toFun x := x.val v s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[ext] theorem ext {x y : Paths R} (h : ∀ v s, coeff (R:=R) v s x = coeff (R:=R) v s y) :
    x = y := Subtype.ext (funext fun v => funext (h v))

theorem coeff_zero (x : Paths R) (v : V) (s : List Edge) (h : ¬D.Composable v s) :
    coeff (R:=R) v s x = 0 := x.property v s h

theorem coeff_one (v : V) (s : List Edge) :
    coeff (R:=R) v s (1 : Paths R) = if s.isEmpty then 1 else 0 := rfl

theorem coeff_mul (x y : Paths R) (v : V) (s : List Edge) :
    coeff (R:=R) v s (x*y) = sumCuts (fun l r => coeff (R:=R) v l x * coeff (R:=R) (finish D v l) r y) s := rfl

instance : Algebra R (Paths R) := Algebra.ofModule
  (fun c x y => by
    apply ext
    intro v s
    simp only [coeff_mul,map_smul,smul_eq_mul,mul_assoc,CompletedPathProduct.sumCuts_mul_left])
  (fun c x y => by
    apply ext
    intro v s
    simp only [coeff_mul,map_smul,smul_eq_mul,mul_left_comm _ c,CompletedPathProduct.sumCuts_mul_left])

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry

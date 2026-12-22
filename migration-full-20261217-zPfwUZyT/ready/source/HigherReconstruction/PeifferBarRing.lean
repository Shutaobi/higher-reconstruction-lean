import HigherReconstruction.PeifferBarQuasi
import HigherReconstruction.HHBarFree

/-!
# A genuine dg-side algebra on Λ ⊕ D, not the componentwise product

The ring here has square-zero odd ideal. It is not the auxiliary
crossed-extension multiplication on D. Its differential recovered
from the bar unary operation is literally (x,u) ↦ (∂u,0).
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
variable (X : Extension k A Λ D) (Q : Chart k Λ D)

/-- Separate type to exclude the componentwise multiplication. -/
def Total (_ : Extension k A Λ D) := Λ × D

instance : AddCommGroup (Total X) := inferInstanceAs (AddCommGroup (Λ × D))
instance : Module k (Total X) := inferInstanceAs (Module k (Λ × D))
instance : One (Total X) := ⟨TwoTerm.unit (U:=Λ) (V:=D)⟩
instance : Mul (Total X) := ⟨fun x y => μ X x y⟩

instance : Ring (Total X) where
  zero_mul x := by change μ X 0 x = 0; rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero (μ X x)
  one_mul x := (target_unit X x).1
  mul_one x := (target_unit X x).2
  mul_assoc x y z := target_assoc X x y z
  left_distrib x y z := map_add (μ X x) y z
  right_distrib x y z := by
    change μ X (x+y) z = μ X x z + μ X y z
    rw [map_add,LinearMap.add_apply]

instance : Algebra k (Total X) := Algebra.ofModule
  (fun r x y => by
    change μ X (r • (x : Λ × D)) y = r • μ X x y
    rw [map_smul,LinearMap.smul_apply])
  (fun r x y => map_smul (μ X x) r y)

def unwrap : Total X ≃ₗ[k] Λ × D := LinearEquiv.refl k _

def quotient : Total X →ₐ[k] A where
  toFun x := X.q (unwrap X x).1
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' x y := map_add X.q (unwrap X x).1 (unwrap X y).1
  map_mul' x y := map_mul X.q (unwrap X x).1 (unwrap X y).1
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    change X.q (r • (1:Λ)) = _
    rw [map_smul,map_one,Algebra.algebraMap_eq_smul_one]

def side : DGSide (target X Q) (Total X) where
  unsuspend := Q.ev.trans (unwrap X).symm
  π := quotient X
  proj _ := rfl
  one := Q.elt_unit
  binary i j := by
    change Q.ev (Coeff.raw Q Q (dg X) [i,j]) = koszulSign k (Q.g i) • μ X (Q.elt i) (Q.elt j)
    rw [Coeff.raw, LinearEquiv.apply_symm_apply]
    change μ X (twist (k:=k) (Q.elt i)) (Q.elt j) = _
    rw [← Q.sign,map_smul,LinearMap.smul_apply]
  higher w len := by
    match w with
    | [] | [_] | [_,_] => simp at len
    | [_,_,_] => simp [target,Coeff.raw,dg]
    | _::_::_::_::_ => rfl

theorem side_d (z : Total X) : unwrap X ((side X Q).dQ z) = (X.bd (unwrap X z).2,0) := by
  obtain ⟨x,rfl⟩ := (side X Q).unsuspend.surjective z
  rw [DGSide.dQ_apply,map_neg]
  change -Q.ev ((target X Q).d₁ x) = TwoTerm.d X (Q.ev x)
  rw [target_d,neg_neg]

theorem side_degree_minus_odd (u v : D) :
    (unwrap X).symm (0,u) * (unwrap X).symm (0,v) = 0 := TwoTerm.square_zero X u v

#print axioms side
#print axioms side_d
#print axioms side_degree_minus_odd
end HigherReconstruction.PeifferBar


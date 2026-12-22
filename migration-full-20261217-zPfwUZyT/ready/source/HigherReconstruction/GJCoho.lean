import HigherReconstruction.GJQuot

/-!
# The actual H⁰ algebra on the existing ordinary cohomology carrier
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

open Ordinary

namespace Coh
variable (S : DG k)

abbrev Z := (whole S.gr).Z 0
abbrev B := (whole S.gr).Bd 0
abbrev H := (whole S.gr).H 0

theorem closed {x : S.T} (hx : x ∈ S.gr.C 0) : S.gr.d x = 0 :=
  S.negative (by decide) (S.gr.shift hx)

def cycle (x : S.T) (hx : x ∈ S.gr.C 0) : Z S :=
  ⟨x,hx,Submodule.mem_top,closed S hx⟩

def mul : Z S →ₗ[k] Z S →ₗ[k] Z S :=
  LinearMap.mk₂ k (fun x y => cycle S (x.val * y.val) (S.weight x.property.1 y.property.1))
    (by intro x y z;apply Subtype.ext;exact add_mul x.val y.val z.val)
    (by intro c x y;apply Subtype.ext;exact smul_mul_assoc c x.val y.val)
    (by intro x y z;apply Subtype.ext;exact mul_add x.val y.val z.val)
    (by intro c x y;apply Subtype.ext;exact mul_smul_comm c x.val y.val)

def cycles : Bilin k (Z S) where
  one := cycle S 1 S.one_mem
  mul := mul S
  left x := Subtype.ext (one_mul x.val)
  right x := Subtype.ext (mul_one x.val)
  assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

theorem bd_iff (z : Z S) :
    z ∈ B S ↔ ∃ u ∈ S.gr.C (-1), z.val = S.gr.d u := by
  constructor
  · rintro ⟨u,hu,_,he⟩
    exact ⟨u,hu,sub_eq_zero.mp he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,Submodule.mem_top,sub_eq_zero.mpr he⟩

theorem two : (cycles S).Two (B S) where
  left x y hy := by
    obtain ⟨u,hu,he⟩ := (bd_iff S y).mp hy
    apply (bd_iff S _).mpr
    refine ⟨x.val * u,S.weight x.property.1 hu,?_⟩
    change x.val * y.val = _
    rw [S.deriv x.property.1,closed S x.property.1,he,zero_mul,zero_add]
    simp [Discrete.parity]
  right x y hx := by
    obtain ⟨u,hu,he⟩ := (bd_iff S x).mp hx
    apply (bd_iff S _).mpr
    refine ⟨u * y.val,S.weight hu y.property.1,?_⟩
    change x.val * y.val = _
    rw [S.deriv hu,closed S y.property.1,he,mul_zero,smul_zero,add_zero]

def algebra : Bilin k (H S) := (two S).quotient

def classOf : Z S →ₗ[k] H S := (B S).mkQ

theorem class_mul (x y : Z S) :
    (algebra S).mul (classOf S x) (classOf S y) = classOf S ((cycles S).mul x y) := rfl

#print axioms two
#print axioms algebra
#print axioms class_mul
end Coh
end HigherReconstruction.PCDual.GZ.Jacobi

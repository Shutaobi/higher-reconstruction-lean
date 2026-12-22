import HigherReconstruction.HHBarStrictDG
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# §4: homogeneous components without any boundedness or finiteness axiom

All sums below use the support of a single element under the actual
internal direct-sum decomposition. No finite-dimensionality, uniform
bound on degrees, or passage to a product is required.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace At
variable (V : ℤ → Submodule k X) (W : ℤ → Submodule k Y)
  [DirectSum.Decomposition V] [DirectSum.Decomposition W]


noncomputable def part (i : ℤ) : X →ₗ[k] X :=
  (V i).subtype.comp ((DirectSum.component k ℤ (fun i => V i) i).comp
    (DirectSum.decomposeLinearEquiv V).toLinearMap)

theorem part_mem (i : ℤ) (x : X) : part V i x ∈ V i :=
  (DirectSum.decompose V x i).property

theorem part_hit {i : ℤ} {x : X} (hx : x ∈ V i) : part V i x = x :=
  DirectSum.decompose_of_mem_same V hx

theorem part_miss {i j : ℤ} {x : X} (hx : x ∈ V j) (ne : j ≠ i) : part V i x = 0 :=
  DirectSum.decompose_of_mem_ne V hx ne

theorem of_parts (L : Submodule k X) (x : X) (h : ∀ i, part V i x ∈ L) : x ∈ L := by
  classical
  rw [← DirectSum.sum_support_decompose V x]
  exact L.sum_mem (fun i _ => h i)

theorem part_map (f : X →ₗ[k] Y) (s : ℤ)
    (grade : ∀ j, ∀ z ∈ V j, f z ∈ W (j+s)) (i : ℤ) (x : X) :
    f (part V i x) = part W (i+s) (f x) := by
  let L := (f.comp (part V i)) - ((part W (i+s)).comp f)
  apply sub_eq_zero.mp
  change x ∈ LinearMap.ker L
  apply of_parts V _ x
  intro j
  change f (part V i (part V j x)) - part W (i+s) (f (part V j x)) = 0
  by_cases h : j = i
  · subst j
    rw [part_hit V (part_mem V i x),part_hit W (grade i _ (part_mem V i x)),sub_self]
  rw [part_miss V (part_mem V j x) h,map_zero,
    part_miss W (grade j _ (part_mem V j x)) (by omega),sub_zero]

theorem part_d (d : X →ₗ[k] X) (grade : ∀ j, ∀ z ∈ V j, d z ∈ V (j+1))
    (i : ℤ) (x : X) : d (part V (i-1) x) = part V i (d x) := by
  rw [part_map V V d 1 grade,Int.sub_add_cancel]

theorem part_closed (d : X →ₗ[k] X) (grade : ∀ j, ∀ z ∈ V j, d z ∈ V (j+1))
    (i : ℤ) (x : X) (hx : d x = 0) : d (part V i x) = 0 := by
  rw [part_map V V d 1 grade,hx,map_zero]

end At

#print axioms At.of_parts
#print axioms At.part_map
#print axioms At.part_closed
end HigherReconstruction.HHBarMap.DGSide



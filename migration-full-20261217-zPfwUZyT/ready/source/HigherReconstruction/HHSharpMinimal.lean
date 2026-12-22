import HigherReconstruction.HHSharpSection
import HigherReconstruction.HHCOSCutTracks
import HigherReconstruction.HHCOSComposite

/-! # The chosen dg models are already minimal.

We take the identity Taylor array, check its strictness, and identify
each suspended alphabet layer with its genuine graded part. Thus the
degree-zero coordinates are those of the actual augmentation π.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHPrimitive
open DGSide

namespace Grading
variable (D : Grading k Q R)

theorem minimal (a : D.Idx) : D.model.m [a] = 0 := D.m_one a

def same : Transition D.model D.model where
  f := Cut.straight LinearMap.id
  grade := by
    apply Cut.straight_grade
    intro a b hb
    exact congrArg D.model.g ((Finsupp.mem_support_single b a (1:k)).mp hb).1
  strict := Cut.straight_strict LinearMap.id rfl
  id0 := fun _ _ => rfl
  amap := by
    rw [Cut.straight_expand,diagonal_id]
    rfl

theorem unary_same : unary D.same.f = LinearMap.id := by
  apply ext_letter
  intro a
  rw [unary_single]
  rfl

theorem same_quasi :
    Function.Bijective (Unary.onH (D.model.d₁_unary D.model D.same.amap)) := by
  apply (Unary.bijective_iff _).mpr
  apply (Unary.minimal_iff (Cut.minUnary D.minimal)).mpr
  rw [D.unary_same,Cut.minUnary D.minimal]
  exact ⟨fun _ _ e => e,fun x _ => ⟨x,0,add_zero x⟩⟩

def toWeight (i : ℤ) : Top k D.model.g (i-1) →ₗ[k] D.W i :=
  (D.side.unsuspend.toLinearMap.comp (out k D.model.g (i-1))).codRestrict _ (by
    intro x
    rw [← D.weight_eq i]
    exact D.side.weight_vec x.val i (fun j hj => (congrArg (·+1) (out_weight x hj)).trans
      (sub_add_cancel i 1)))

theorem toWeight_apply (i : ℤ) (x : Top k D.model.g (i-1)) :
    (D.toWeight i x).val = D.basis.repr.symm x.val := rfl

theorem toWeight_bijective (i : ℤ) : Function.Bijective (D.toWeight i) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply D.basis.repr.symm.injective
    exact congrArg (fun z : D.W i => z.val) e
  · intro x
    have hx : D.basis.repr x.val ∈ Top k D.model.g (i-1) := by
      apply (Finsupp.mem_supported k _).mpr
      intro j hj
      change D.wt j - 1 = i-1
      rw [D.support_of_mem x.property hj]
    exact ⟨⟨_,hx⟩,Subtype.ext (D.basis.repr.symm_apply_apply x.val)⟩

def weights (i : ℤ) : Top k D.model.g (i-1) ≃ₗ[k] D.W i :=
  LinearEquiv.ofBijective _ (D.toWeight_bijective i)

theorem lift_zero (z : D.ZeroPart) (r : R) : ∃ x ∈ D.W 0, D.π x = r := by
  letI := D.internal.chooseDecomposition
  obtain ⟨x,rfl⟩ := z.1 r
  have e : D.π.toLinearMap.comp (At.part D.W 0) = D.π.toLinearMap := by
    apply D.basis.ext
    intro a
    rw [LinearMap.comp_apply]
    by_cases h : D.wt a = 0
    · rw [At.part_hit D.W (h ▸ D.basis_mem a)]
    rw [At.part_miss D.W (D.basis_mem a) h,map_zero]
    exact (D.kill _ h _ (D.basis_mem a)).symm
  exact ⟨_,At.part_mem D.W 0 x,LinearMap.congr_fun e x⟩

theorem coordinates (z : D.ZeroPart) : Function.Bijective D.model.zeroCoordinates := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have e : (D.toWeight 0 x).val = 0 := z.2 _ (D.toWeight 0 x).property hx
    exact (D.toWeight_bijective 0).injective
      ((show D.toWeight 0 x = 0 from Subtype.ext e).trans (map_zero _).symm)
  · intro r
    obtain ⟨x,hx,e⟩ := D.lift_zero z r
    obtain ⟨v,hv⟩ := (D.toWeight_bijective 0).surjective ⟨x,hx⟩
    exact ⟨v,(congrArg (fun y : D.W 0 => D.π y.val) hv).trans e⟩

end Grading

end HigherReconstruction.HHSharp

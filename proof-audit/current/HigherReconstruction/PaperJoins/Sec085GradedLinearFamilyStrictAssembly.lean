import HigherReconstruction.PeifferWindowAdjoin
import HigherReconstruction.HHCOSTauAlgebra

/-! Assemble an actual homogeneous family from a fixed source DGA
grading. No equivalence of algebra models is presumed. Intended for the
unlifted Word→SY evaluator, whose domain and codomain label universes
differ, so that both total DGAs are never spuriously identified. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide
open scoped DirectSum
universe u
variable {k : Type u} [Field k] (X Y : AlgebraDG k)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def nativeGradeProduct85 {p q : ℤ} (x : X.W p) (y : X.W q) : X.W (p+q) :=
  ⟨x.val*y.val,X.valid.product x.property y.property⟩

def nativeGradeDifferential85 {p : ℤ} (x : X.W p) : X.W (p+1) :=
  ⟨X.d x.val,X.valid.shift x.property⟩

/-- Data of the actual graded-chain algebra morphism on each homogeneous
part of the fixed source algebra. -/
structure NativeGradeFamily85 where
  part : ∀ i : ℤ, X.W i →ₗ[k] Y.T
  grade : ∀ i x, part i x ∈ Y.W i
  one : part 0 ⟨1,X.valid.unit⟩ = 1
  mul : ∀ (i j : ℤ) (x : X.W i) (y : X.W j),
    part (i+j) (nativeGradeProduct85 X x y) = part i x * part j y
  chain : ∀ (i : ℤ) (x : X.W i),
    part (i+1) (nativeGradeDifferential85 X x) = Y.d (part i x)

namespace NativeGradeFamily85
variable {X Y} (F : NativeGradeFamily85 X Y)

def assemble : X.T →ₗ[k] Y.T :=
  (DirectSum.toModule k ℤ Y.T F.part).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap X.W) X.valid.grading).symm.toLinearMap

theorem onGrade (n : ℤ) (z : X.W n) : F.assemble z.val = F.part n z := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap X.W) X.valid.grading
  let w := DirectSum.lof k ℤ (fun i => X.W i) n z
  have e : s w=z.val := DirectSum.coeLinearMap_of X.W n z
  change DirectSum.toModule k ℤ Y.T F.part (s.symm z.val) = _
  rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]

/-- Additive induction over the actual internal direct sum.
Every homogeneous component uses the same original element. -/
theorem nativeGradeInduction85 (P : X.T → Prop) (z : X.T)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (hgrade : ∀ i (x : X.W i), P x.val) : P z := by
  obtain ⟨a,rfl⟩ := X.valid.grading.2 z
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simpa only [map_zero] using h0
  · intro i x
    change P ((DirectSum.coeLinearMap X.W) (DirectSum.of (fun j : ℤ => ↥(X.W j)) i x))
    rw [DirectSum.coeLinearMap_of]
    exact hgrade i x
  · intro a b ha hb
    rw [map_add]
    exact hadd _ _ ha hb

theorem assemble_mul (a b : X.T) : F.assemble (a*b)=F.assemble a*F.assemble b := by
  have hleft : ∀ i (x : X.W i) b, F.assemble (x.val*b)=F.assemble x.val*F.assemble b := by
    intro i x b
    refine nativeGradeInduction85 (X:=X) (fun b => F.assemble (x.val*b)=F.assemble x.val*F.assemble b) b ?_ ?_ ?_
    · simp only [mul_zero,map_zero]
    · intro u v hu hv
      rw [mul_add, map_add, hu,hv,map_add,mul_add]
    · intro j y
      rw [F.onGrade i x, F.onGrade j y]
      exact (F.onGrade (i+j) (nativeGradeProduct85 X x y)).trans (F.mul i j x y)
  refine nativeGradeInduction85 (X:=X) (fun a => F.assemble (a*b)=F.assemble a*F.assemble b) a ?_ ?_ ?_
  · simp only [zero_mul,map_zero]
  · intro u v hu hv
    rw [add_mul,map_add,hu,hv,map_add,add_mul]
  · intro i x
    exact hleft i x b

theorem assemble_chain (a : X.T) : F.assemble (X.d a)=Y.d (F.assemble a) := by
  refine nativeGradeInduction85 (X:=X) (fun a => F.assemble (X.d a)=Y.d (F.assemble a)) a ?_ ?_ ?_
  · simp only [map_zero]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,map_add,map_add]
  · intro i x
    rw [F.onGrade i x]
    exact (F.onGrade (i+1) (nativeGradeDifferential85 X x)).trans (F.chain i x)

/-- Strict total map of the exact same homogeneous comparison. -/
def strict : StrictDG X.W X.d Y.W Y.d where
  alg := AlgHom.ofLinearMap F.assemble
    ((F.onGrade 0 ⟨1,X.valid.unit⟩).trans F.one) F.assemble_mul
  grade := by
    intro i x h
    change F.assemble x ∈ Y.W i
    rw [F.onGrade i ⟨x,h⟩]
    exact F.grade i ⟨x,h⟩
  chain := F.assemble_chain

theorem strict_onGrade (i : ℤ) (x : X.W i) : F.strict.alg x.val = F.part i x :=
  F.onGrade i x

#print axioms NativeGradeFamily85.assemble_mul
#print axioms NativeGradeFamily85.strict
#print axioms NativeGradeFamily85.strict_onGrade
end NativeGradeFamily85
end HigherReconstruction.PeifferBar.Adjoined
end

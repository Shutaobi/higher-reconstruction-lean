import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMergeTwo
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Outer contraction face on a chosen nested length-two summand
The block is a map on the actual k-balanced triple tensor. It lands
in the remaining inner object and its unchanged innermost degree.
Extension over every inner summand is deliberately separate.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (A B : BoundedCoh R) (q : ℤ) := (block k K A 0 B q : Type (u+1))

private abbrev TwoNested (q : ℤ) (i j : OneIdx K) :=
  Z k K i.1.val B (q+1-i.2) ⊗[k]
    (Z k K j.1.val i.1.val (i.2+1-j.2) ⊗[k] Z k K A j.1.val j.2)

/-- Actual selected tensor summand in the recursive length-two block. -/
def exposeTwo (q : ℤ) (i j : OneIdx K) :
    TwoNested k K (A:=A) (B:=B) q i j →ₗ[k] (block k K A 2 B q : Type (u+1)) :=
  (layerIn k K 1 q i).comp
    (TensorProduct.map LinearMap.id (layerIn k K (A:=A) (B:=i.1.val) 0 i.2 j))

private theorem outerInput (q r p : ℤ) : q+1-r = (q+1-p)+1-(r+1-p) := by omega
private theorem outerOutput (q p : ℤ) : (q+1-p)+1 = (q+1)+1-p := by omega

private def shiftOuter {p q : ℤ} (h : p = q) : Z k K A B p →ₗ[k] Z k K A B q := by
  subst q
  exact LinearMap.id

private theorem shiftOuter_up {p q : ℤ} (h : p = q) (g : Homogeneous A B p) :
    shiftOuter k K h (ULift.up g) = ULift.up (regrade h g) := by
  subst q
  rfl

private def mergeSelectedPair (q : ℤ) (i j : OneIdx K) :
    (Z k K i.1.val B (q+1-i.2) ⊗[k] Z k K j.1.val i.1.val (i.2+1-j.2)) →ₗ[k]
      Z k K j.1.val B ((q+1)+1-j.2) :=
  (shiftOuter k K (outerOutput q j.2)).comp
    ((TensorProduct.lift (mergePair k K (A:=j.1.val) (B:=B) i.1.val
        (q+1-j.2) (i.2+1-j.2))).comp
      (TensorProduct.map (shiftOuter k K (outerInput q i.2 j.2)) LinearMap.id))

private theorem mergePair_up_read (X : BoundedCoh R) (q p : ℤ)
    {C D : BoundedCoh R} (g : Homogeneous X D (q+1-p)) (f : Homogeneous C X p) :
    mergePair k K X q p (ULift.up g) (ULift.up f) =
      ULift.up (regrade (show p+(q+1-p) = q+1 by omega) (compose g f)) := rfl

private theorem mergeSelectedPair_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) :
    mergeSelectedPair k K q i j (ULift.up g ⊗ₜ[k] ULift.up h) =
      ULift.up (regrade
        (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) := by
  simp only [mergeSelectedPair, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, shiftOuter_up, TensorProduct.lift.tmul, mergePair_up_read]
  rw [compose_regrade_outer_word, regrade_regrade_word, regrade_regrade_word]

/-- The dε_Y face on g ε_Y h ε_X f, at the chosen outer and inner keys.
The sign is (-1)^deg(g), not the inner prefix sign. -/
def outerMergeSelected (q : ℤ) (i j : OneIdx K) :
    TwoNested k K (A:=A) (B:=B) q i j →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) :=
  degreeSign k (q+1-i.2) •
    (layerIn k K 0 (q+1) j).comp
      ((TensorProduct.map (mergeSelectedPair k K (B:=B) q i j) LinearMap.id).comp
        (TensorProduct.assoc k (Z k K i.1.val B (q+1-i.2))
          (Z k K j.1.val i.1.val (i.2+1-j.2)) (Z k K A j.1.val j.2)).symm.toLinearMap)

theorem exposeTwo_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (f : Homogeneous A j.1.val j.2) :
    exposeTwo k K q i j (ULift.up g ⊗ₜ[k] (ULift.up h ⊗ₜ[k] ULift.up f)) =
      layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f) := by
  simp only [exposeTwo, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem outerMergeSelected_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (f : Homogeneous A j.1.val j.2) :
    outerMergeSelected k K q i j (ULift.up g ⊗ₜ[k] (ULift.up h ⊗ₜ[k] ULift.up f)) =
      degreeSign k (q+1-i.2) • onePure k K (q+1) j
        (regrade (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) f := by
  calc
    _ = degreeSign k (q+1-i.2) • layerIn k K 0 (q+1) j
        (mergeSelectedPair k K q i j (ULift.up g ⊗ₜ[k] ULift.up h) ⊗ₜ[k] ULift.up f) := by
      simp only [outerMergeSelected, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
    _ = _ := congrArg (fun z : Z k K j.1.val B ((q+1)+1-j.2) =>
      degreeSign k (q+1-i.2) • layerIn k K 0 (q+1) j (z ⊗ₜ[k] ULift.up f))
        (mergeSelectedPair_pure k K q i j g h)

#print axioms exposeTwo_pure
#print axioms outerMergeSelected
#print axioms outerMergeSelected_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

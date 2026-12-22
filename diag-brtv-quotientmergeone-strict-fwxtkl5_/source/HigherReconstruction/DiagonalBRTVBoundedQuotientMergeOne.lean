import HigherReconstruction.DiagonalBRTVBoundedQuotientWord

/-!
# The dε face of a one-contraction word

For g ε_X f, the contraction face is (-1)^deg(g) g f. This face
is defined on the balanced tensor over k, then summed over the
actual intermediate object and tail degree, not only on formal pairs.
The two internal differential faces are not part of this file.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Zero (A B : BoundedCoh R) (q : ℤ) :=
  (block k K A 0 B q : Type (u+1))

private theorem mergeDegree (q p : ℤ) : p+(q+1-p) = q+1 := by omega

/-- Actual bilinear composition after removing the single contraction. -/
def mergePair (X : BoundedCoh R) (q p : ℤ) :
    Zero k K X B (q+1-p) →ₗ[k] Zero k K A X p →ₗ[k] Zero k K A B (q+1) where
  toFun g :=
    { toFun := fun f => ULift.up ((compose g.down f.down) |> regrade (mergeDegree q p))
      map_add' := by
        intro f₁ f₂
        change ULift.up (regrade (mergeDegree q p) (compose g.down (f₁.down + f₂.down))) =
          ULift.up (regrade (mergeDegree q p) (compose g.down f₁.down) +
            regrade (mergeDegree q p) (compose g.down f₂.down))
        rw [BoundedCoh.comp_add_right]
        apply congrArg ULift.up
        funext i
        apply LinearMap.ext
        intro x
        simp only [regrade_eval, Pi.add_apply, LinearMap.add_apply, map_add]
      map_smul' := by
        intro c f
        change ULift.up (regrade (mergeDegree q p) (compose g.down (algebraMap k R c • f.down))) =
          ULift.up (algebraMap k R c • regrade (mergeDegree q p) (compose g.down f.down))
        rw [BoundedCoh.comp_smul_right]
        apply congrArg ULift.up
        funext i
        apply LinearMap.ext
        intro x
        simp only [regrade_eval, Pi.smul_apply, LinearMap.smul_apply, map_smul] }
  map_add' := by
    intro g₁ g₂
    apply LinearMap.ext
    intro f
    change ULift.up (regrade (mergeDegree q p) (compose (g₁.down+g₂.down) f.down)) =
      ULift.up (regrade (mergeDegree q p) (compose g₁.down f.down) +
        regrade (mergeDegree q p) (compose g₂.down f.down))
    rw [BoundedCoh.comp_add_left]
    apply congrArg ULift.up
    funext i
    apply LinearMap.ext
    intro x
    simp only [regrade_eval, Pi.add_apply, LinearMap.add_apply, map_add]
  map_smul' := by
    intro c g
    apply LinearMap.ext
    intro f
    change ULift.up (regrade (mergeDegree q p) (compose (algebraMap k R c • g.down) f.down)) =
      ULift.up (algebraMap k R c • regrade (mergeDegree q p) (compose g.down f.down))
    rw [BoundedCoh.comp_smul_left]
    apply congrArg ULift.up
    funext i
    apply LinearMap.ext
    intro x
    simp only [regrade_eval, Pi.smul_apply, LinearMap.smul_apply, map_smul]

/-- The dε face descends to the actual tensor product. -/
def mergeSlice (X : BoundedCoh R) (q p : ℤ) :
    (Zero k K X B (q+1-p) ⊗[k] Zero k K A X p) →ₗ[k] Zero k K A B (q+1) :=
  degreeSign k (q+1-p) • TensorProduct.lift (mergePair k K X q p)

theorem mergeSlice_pure (X : BoundedCoh R) (q p : ℤ)
    (g : Homogeneous X B (q+1-p)) (f : Homogeneous A X p) :
    mergeSlice k K X q p (ULift.up g ⊗ₜ[k] ULift.up f) =
      ULift.up (algebraMap k R (degreeSign k (q+1-p)) •
        regrade (mergeDegree q p) (compose g f)) := by
  exact congrArg (fun y : Zero k K A B (q+1) =>
    ULift.up (algebraMap k R (degreeSign k (q+1-p)) • y.down))
    (TensorProduct.lift.tmul (f' := mergePair k K X q p) (ULift.up g) (ULift.up f))

/-- The full length-one dε face, defined simultaneously over every
intermediate killed object and every possible tail degree. -/
def mergeOne (q : ℤ) :
    (block k K A 1 B q : Type (u+1)) →ₗ[k] Zero k K A B (q+1) := by
  classical
  exact DirectSum.toModule k ({X : BoundedCoh R // K X} × ℤ)
    (Zero k K A B (q+1)) (fun x => mergeSlice k K x.1.val q x.2)

#print axioms mergePair
#print axioms mergeSlice_pure
#print axioms mergeOne

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

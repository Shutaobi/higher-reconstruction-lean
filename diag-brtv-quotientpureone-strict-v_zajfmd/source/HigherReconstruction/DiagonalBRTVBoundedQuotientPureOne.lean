import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareSigns

/-! Pure tensor readback on the original length-one quotient carrier.
The three faces are the verified maps, not operations on a substitute
free syntax. This is ingress for the separate square proof. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

abbrev OneIdx := {X : BoundedCoh R // K X} × ℤ

private abbrev PureSlice (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
    (block k K A 0 i.1.val i.2 : Type (u+1))

def onePure (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (f : Homogeneous A i.1.val i.2) : (block k K A 1 B q : Type (u+1)) := by
  classical
  exact DirectSum.lof k (OneIdx K) (PureSlice k K (A:=A) (B:=B) q) i
    (ULift.up g ⊗ₜ[k] ULift.up f)

theorem mergeOne_pure (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (f : Homogeneous A i.1.val i.2) :
    mergeOne k K q (onePure k K q i g f) =
      ULift.up (algebraMap k R (degreeSign k (q+1-i.2)) •
        regrade (show i.2+(q+1-i.2) = q+1 by omega) (compose g f)) := by
  classical
  calc
    _ = mergeSlice k K i.1.val q i.2 (ULift.up g ⊗ₜ[k] ULift.up f) :=
      DirectSum.toModule_lof (R:=k) (M:=PureSlice k K (A:=A) (B:=B) q)
        (φ:=fun j => mergeSlice k K j.1.val q j.2) i (ULift.up g ⊗ₜ[k] ULift.up f)
    _ = _ := mergeSlice_pure k K i.1.val q i.2 g f

theorem internalOne_pure (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (f : Homogeneous A i.1.val i.2) :
    internalOne k K q (onePure k K q i g f) =
      onePure k K (q+1) i (regrade
        (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)) f +
      degreeSign k (q+1-i.2-1) •
        onePure k K (q+1) (i.1,i.2+1) (regrade
          (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g) (delta i.2 f) := by
  classical
  let φ : (j : OneIdx K) → PureSlice k K (A:=A) (B:=B) q j →ₗ[k]
      (block k K A 1 B (q+1) : Type (u+1)) :=
    fun j => outer k K (A:=A) (B:=B) q j + inner k K (A:=A) (B:=B) q j
  calc
    _ = φ i (ULift.up g ⊗ₜ[k] ULift.up f) :=
      DirectSum.toModule_lof (R:=k) (M:=PureSlice k K (A:=A) (B:=B) q)
        (φ:=φ) i (ULift.up g ⊗ₜ[k] ULift.up f)
    _ = _ := by
      rw [show φ i = outer k K (A:=A) (B:=B) q i +
        inner k K (A:=A) (B:=B) q i from rfl, LinearMap.add_apply, outer_pure, inner_pure]
      rfl

#print axioms onePure
#print axioms mergeOne_pure
#print axioms internalOne_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareLow

/-!
# The inner contraction-removal face on native length-two words
The prefix g ε_Y contributes (-1)^(deg(g)-1). On the tail h ε_X f
reuse the actual signed mergeOne, so the total inner-merge sign is
(-1)^(deg(g)-1+deg(h)).
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (A B : BoundedCoh R) (d : ℤ) :=
  (block k K A 0 B d : Type (u+1))

private abbrev Slice (n : ℕ) (q : ℤ) (i : OneIdx K) :=
  Z k K i.1.val B (q+1-i.2) ⊗[k] (block k K A n i.1.val i.2 : Type (u+1))

def layerIn (n : ℕ) (q : ℤ) (i : OneIdx K) :
    Slice k K (A:=A) (B:=B) n q i →ₗ[k] (block k K A (n+1) B q : Type (u+1)) := by
  classical
  exact DirectSum.lof k (OneIdx K) (Slice k K (A:=A) (B:=B) n q) i

private theorem innerDegree (q r : ℤ) : q+1-r = (q+1)+1-(r+1) := by omega

private def shiftZTwo {p q : ℤ} (h : p = q) : Z k K A B p →ₗ[k] Z k K A B q := by
  subst q
  exact LinearMap.id

private theorem shiftZTwo_up {p q : ℤ} (h : p = q) (x : Homogeneous A B p) :
    shiftZTwo k K h (ULift.up x) = ULift.up (regrade h x) := by
  subst q
  rfl

/-- Map on the actual outer summand, applying the compiled length-one
contraction face to the genuine tail and retaining the outer object. -/
def innerMergeSliceTwo (q : ℤ) (i : OneIdx K) :
    Slice k K (A:=A) (B:=B) 1 q i →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) :=
  degreeSign k (q+1-i.2-1) •
    (layerIn k K 0 (q+1) (i.1,i.2+1)).comp
      (TensorProduct.map (shiftZTwo k K (innerDegree q i.2))
        (mergeOne k K (A:=A) (B:=i.1.val) i.2))

def innerMergeTwo (q : ℤ) :
    (block k K A 2 B q : Type (u+1)) →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k (OneIdx K) (block k K A 1 B (q+1) : Type (u+1))
    (fun i => innerMergeSliceTwo k K (A:=A) (B:=B) q i)

theorem innerMergeTwo_read (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    innerMergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v)) =
      degreeSign k (q+1-i.2-1) •
        layerIn k K 0 (q+1) (i.1,i.2+1)
          (ULift.up (regrade (innerDegree q i.2) g) ⊗ₜ[k] mergeOne k K i.2 v) := by
  classical
  calc
    _ = innerMergeSliceTwo k K (A:=A) (B:=B) q i (ULift.up g ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k) (M:=Slice k K (A:=A) (B:=B) 1 q)
        (φ:=fun j => innerMergeSliceTwo k K (A:=A) (B:=B) q j) i (ULift.up g ⊗ₜ[k] v)
    _ = _ := by
      simp only [innerMergeSliceTwo, LinearMap.smul_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, shiftZTwo_up]

theorem innerMergeTwo_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (f : Homogeneous A j.1.val j.2) :
    innerMergeTwo k K q (layerIn k K 1 q i
      (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f)) =
      degreeSign k (q+1-i.2-1) •
        layerIn k K 0 (q+1) (i.1,i.2+1)
          (ULift.up (regrade (innerDegree q i.2) g) ⊗ₜ[k]
            ULift.up (algebraMap k R (degreeSign k (i.2+1-j.2)) •
              regrade (show j.2+(i.2+1-j.2) = i.2+1 by omega) (compose h f))) := by
  rw [innerMergeTwo_read, mergeOne_pure]

#print axioms innerMergeTwo
#print axioms innerMergeTwo_read
#print axioms innerMergeTwo_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMergeSelected

/-!
# Outer contraction-removal on the entire length-two block
Curry each verified selected face, extend across the actual inner
direct sum, balance with the outer Hom tensor, and extend across
the outer direct sum. No projection or choice of a pure presentation.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev OuterFactor (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1))

private abbrev TailFactor (i j : OneIdx K) :=
  (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
    (block k K A 0 j.1.val j.2 : Type (u+1))

private abbrev Target (q : ℤ) := (block k K A 1 B (q+1) : Type (u+1))

/-- Linearity in the entire inner tail, with the outer homogeneous
arrow still a linear variable. -/
def outerTail (q : ℤ) (i : OneIdx K) :
    (block k K A 1 i.1.val i.2 : Type (u+1)) →ₗ[k]
      OuterFactor k K (B:=B) q i →ₗ[k] Target k K (A:=A) (B:=B) q := by
  classical
  exact DirectSum.toModule k (OneIdx K) _
    (fun j => (TensorProduct.curry (outerMergeSelected k K (A:=A) (B:=B) q i j)).flip)

private def outerSlice (q : ℤ) (i : OneIdx K) :
    (OuterFactor k K (B:=B) q i ⊗[k] (block k K A 1 i.1.val i.2 : Type (u+1))) →ₗ[k]
      Target k K (A:=A) (B:=B) q :=
  TensorProduct.lift (outerTail k K (A:=A) (B:=B) q i).flip

def outerMergeTwo (q : ℤ) :
    (block k K A 2 B q : Type (u+1)) →ₗ[k] Target k K (A:=A) (B:=B) q := by
  classical
  exact DirectSum.toModule k (OneIdx K) _ (outerSlice k K (A:=A) (B:=B) q)

private theorem outerTail_read (q : ℤ) (i j : OneIdx K)
    (v : TailFactor k K (A:=A) i j) :
    outerTail k K (B:=B) q i (layerIn k K 0 i.2 j v) =
      (TensorProduct.curry (outerMergeSelected k K (A:=A) (B:=B) q i j)).flip v := by
  classical
  exact DirectSum.toModule_lof (R:=k) (M:=TailFactor k K (A:=A) i)
    (φ:=fun j => (TensorProduct.curry (outerMergeSelected k K (A:=A) (B:=B) q i j)).flip) j v

/-- The real outer linear map restricts to the earlier selected map on
the entire chosen triple tensor, not merely on nested pure elements. -/
theorem outerMergeTwo_expose (q : ℤ) (i j : OneIdx K) :
    (outerMergeTwo k K (A:=A) (B:=B) q).comp (exposeTwo k K q i j) =
      outerMergeSelected k K q i j := by
  classical
  apply TensorProduct.ext'
  intro g v
  change outerMergeTwo k K q (exposeTwo k K q i j (g ⊗ₜ[k] v)) =
    outerMergeSelected k K q i j (g ⊗ₜ[k] v)
  have e : exposeTwo k K q i j (g ⊗ₜ[k] v) =
      layerIn k K 1 q i (g ⊗ₜ[k] layerIn k K 0 i.2 j v) := by
    simp only [exposeTwo, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [e]
  calc
    _ = outerSlice k K q i (g ⊗ₜ[k] layerIn k K 0 i.2 j v) :=
      DirectSum.toModule_lof (R:=k)
        (M:=fun x => OuterFactor k K (B:=B) q x ⊗[k] (block k K A 1 x.1.val x.2 : Type (u+1)))
        (φ:=outerSlice k K (A:=A) (B:=B) q) i _
    _ = outerTail k K q i (layerIn k K 0 i.2 j v) g := by
      exact TensorProduct.lift.tmul (f':=(outerTail k K (A:=A) (B:=B) q i).flip) g _
    _ = _ := by
      rw [outerTail_read]
      exact TensorProduct.curry_apply (outerMergeSelected k K q i j) g v

theorem outerMergeTwo_read (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (f : Homogeneous A j.1.val j.2) :
    outerMergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f)) =
      degreeSign k (q+1-i.2) • onePure k K (q+1) j
        (regrade (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) f := by
  rw [← exposeTwo_pure]
  have h' := LinearMap.congr_fun (outerMergeTwo_expose k K (A:=A) (B:=B) q i j)
    (ULift.up g ⊗ₜ[k] (ULift.up h ⊗ₜ[k] ULift.up f))
  exact h'.trans (outerMergeSelected_pure k K q i j g h f)

#print axioms outerMergeTwo
#print axioms outerMergeTwo_expose
#print axioms outerMergeTwo_read

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

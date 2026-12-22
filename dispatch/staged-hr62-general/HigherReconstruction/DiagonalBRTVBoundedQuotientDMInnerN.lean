import HigherReconstruction.DiagonalBRTVBoundedQuotientDMReadN
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareSigns

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem dmInnerN (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (w : (block k K A (n+1) i.1.val i.2 : Type (u+1))) :
    let z := mmPush k K (A:=A) (B:=B) (n+1) q i g w
    internalN k K A (n+1) B (q+1) (innerMergeSuccN k K n (mergeN k K A n) q z) +
      innerMergeSuccN k K n (mergeN k K A n) (q+1) (internalN k K A (n+2) B q z) =
      mmPush k K (A:=A) (B:=B) n ((q+1)+1) (mmNext K (mmNext K i))
        (mmShift K (q+1) (mmNext K i) (mmShift K q i g))
        (internalN k K A n i.1.val (i.2+1) (mergeN k K A n i.1.val i.2 w) +
          mergeN k K A n i.1.val (i.2+1) (internalN k K A (n+1) i.1.val i.2 w)) := by
  dsimp only
  let c := q+1-i.2
  let s := degreeSign k (c-1)
  let g' := mmShift K q i g
  let dg := dmDelta K q i g
  let z := mmPush k K (A:=A) (B:=B) (n+1) q i g w
  let u := mergeN k K A n i.1.val i.2 w
  let v := internalN k K A (n+1) i.1.val i.2 w
  let P := mmPush k K (A:=A) (B:=B) n (q+1) (mmNext K i) g'
  let H := mmPush k K (A:=A) (B:=B) (n+1) (q+1) i dg
  let Y := mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) g'
  let T := mmPush k K (A:=A) (B:=B) n ((q+1)+1) (mmNext K i) (mmShift K (q+1) i dg)
  let Z := mmPush k K (A:=A) (B:=B) n ((q+1)+1) (mmNext K (mmNext K i))
    (mmShift K (q+1) (mmNext K i) g')
  let m := internalN k K A n i.1.val (i.2+1) u
  let d := mergeN k K A n i.1.val (i.2+1) v
  let I := innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) q
  let I' := innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) (q+1)
  have e₀ : (q+1)+1-(mmNext K i).2-1 = c-1 := by
    change (q+1)+1-(i.2+1)-1 = c-1
    dsimp [c]
    omega
  have e₁ : (q+1)+1-i.2-1 = c := by dsimp [c]; omega
  have hI₀ : I z = s • P u := dmPush_Minner k K (A:=A) (B:=B) n q i g w
  have hD₀ : internalN k K A (n+2) B q z = H w + s • Y v :=
    dmPush_D k K (A:=A) (B:=B) (n+1) q i g w
  have hD_I : internalN k K A (n+1) B (q+1) (P u) = T u + s • Z m := by
    have h := dmPush_D k K (A:=A) (B:=B) n (q+1) (mmNext K i) g' u
    rw [congrArg (degreeSign k) e₀, dmDelta_shift K q i g] at h
    exact h
  have hI_Dhead : I' (H w) = degreeSign k c • T u := by
    have h := dmPush_Minner k K (A:=A) (B:=B) n (q+1) i dg w
    rw [congrArg (degreeSign k) e₁] at h
    exact h
  have hI_Dtail : I' (Y v) = s • Z d := by
    have h := dmPush_Minner k K (A:=A) (B:=B) n (q+1) (mmNext K i) g' v
    rw [congrArg (degreeSign k) e₀] at h
    exact h
  have hs₂ : s*s = 1 := by
    by_cases hp : (c-1)%2 = 0 <;> simp [s, degreeSign, hp]
  have hcancel : s • T u + degreeSign k c • T u = 0 := by
    rw [← add_smul]
    dsimp only [s]
    rw [degreeSign_pred_word, neg_add_cancel, zero_smul]
  change internalN k K A (n+1) B (q+1) (I z) + I' (internalN k K A (n+2) B q z) = Z (m+d)
  rw [hI₀, hD₀, map_smul (internalN k K A (n+1) B (q+1)), hD_I,
    map_add I', hI_Dhead, map_smul I', hI_Dtail]
  simp only [smul_add, smul_smul, hs₂, one_smul, map_add]
  calc
    _ = (s • T u + degreeSign k c • T u) + (Z m + Z d) := by abel
    _ = _ := by rw [hcancel, zero_add]

theorem dmInner_all (n : ℕ) (q : ℤ)
    (ih : ∀ (X : BoundedCoh R) (r : ℤ),
      (internalN k K A n X (r+1)).comp (mergeN k K A n X r) +
        (mergeN k K A n X (r+1)).comp (internalN k K A (n+1) X r) = 0) :
    (internalN k K A (n+1) B (q+1)).comp
        (innerMergeSuccN k K n (mergeN k K A n) q) +
      (innerMergeSuccN k K n (mergeN k K A n) (q+1)).comp (internalN k K A (n+2) B q) = 0 := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A (n+1) i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x w
  cases x with
  | up g =>
    let z := mmPush k K (A:=A) (B:=B) (n+1) q i g w
    change internalN k K A (n+1) B (q+1) (innerMergeSuccN k K n (mergeN k K A n) q z) +
      innerMergeSuccN k K n (mergeN k K A n) (q+1) (internalN k K A (n+2) B q z) = 0
    have hz : internalN k K A n i.1.val (i.2+1) (mergeN k K A n i.1.val i.2 w) +
        mergeN k K A n i.1.val (i.2+1) (internalN k K A (n+1) i.1.val i.2 w) = 0 :=
      LinearMap.congr_fun (ih i.1.val i.2) w
    rw [dmInnerN k K (A:=A) (B:=B) n q i g w, hz, map_zero]

#print axioms dmInnerN
#print axioms dmInner_all
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

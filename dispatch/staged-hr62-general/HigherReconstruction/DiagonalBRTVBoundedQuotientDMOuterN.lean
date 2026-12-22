import HigherReconstruction.DiagonalBRTVBoundedQuotientDMReadN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeHeadN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNSigns

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem dmOuter_selected (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    let w := mmPush k K (A:=A) (B:=i.1.val) n i.2 j h v
    let z := mmPush k K (A:=A) (B:=B) (n+1) q i g w
    internalN k K A (n+1) B (q+1) (outerMergeN k K n q z) +
      outerMergeN k K n (q+1) (internalN k K A (n+2) B q z) = 0 := by
  dsimp only
  let c := q+1-i.2
  let b := i.2+1-j.2
  let s := degreeSign k (c-1)
  let Q := (q+1)+1
  let gh := mmJoin K q i j g h
  let g' := mmShift K q i g
  let h' := mmShift K i.2 j h
  let dg := dmDelta K q i g
  let dh := dmDelta K i.2 j h
  let v' := internalN k K A n j.1.val j.2 v
  let w := mmPush k K (A:=A) (B:=i.1.val) n i.2 j h v
  let z := mmPush k K (A:=A) (B:=B) (n+1) q i g w
  let P := mmPush k K (A:=A) (B:=B) n (q+1) j gh v
  let H := mmPush k K (A:=A) (B:=B) (n+1) (q+1) i dg w
  let F := mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) g'
  let V := mmPush k K (A:=A) (B:=i.1.val) n (i.2+1) j dh v
  let W := mmPush k K (A:=A) (B:=i.1.val) n (i.2+1) (mmNext K j) h' v'
  let U := mmPush k K (A:=A) (B:=B) n Q j (dmDelta K (q+1) j gh) v
  let X := mmPush k K (A:=A) (B:=B) n Q j (mmJoin K (q+1) i j dg h) v
  let Y := mmPush k K (A:=A) (B:=B) n Q j (mmJoin K (q+1) (mmNext K i) j g' dh) v
  let Z := mmPush k K (A:=A) (B:=B) n Q (mmNext K j) (mmShift K (q+1) j gh) v'
  let O := outerMergeN k K (A:=A) (B:=B) n q
  let O' := outerMergeN k K (A:=A) (B:=B) n (q+1)
  let L := O'.comp F
  have e₀ : (q+1)+1-(mmNext K i).2 = c := by
    change (q+1)+1-(i.2+1) = c
    dsimp [c]
    omega
  have e₁ : (q+1)+1-i.2 = c+1 := by dsimp [c]; omega
  have e₂ : (q+1)+1-j.2-1 = b+c-1 := by dsimp [b,c]; omega
  have hO : O z = degreeSign k c • P := mmOuter_read k K (A:=A) (B:=B) n q i j g h v
  have hD₁ : internalN k K A (n+1) B (q+1) P = U + degreeSign k (b+c-1) • Z := by
    have t := dmPush_D k K (A:=A) (B:=B) n (q+1) j gh v
    rw [congrArg (degreeSign k) e₂] at t
    exact t
  have hD₀ : internalN k K A (n+2) B q z = H + s • F (internalN k K A (n+1) i.1.val i.2 w) :=
    dmPush_D k K (A:=A) (B:=B) (n+1) q i g w
  have hw : internalN k K A (n+1) i.1.val i.2 w = V + degreeSign k (b-1) • W :=
    dmPush_D k K (A:=A) (B:=i.1.val) n i.2 j h v
  have hOH : O' H = degreeSign k (c+1) • X := by
    have t := mmOuter_read k K (A:=A) (B:=B) n (q+1) i j dg h v
    rw [congrArg (degreeSign k) e₁] at t
    exact t
  have hLV : L V = degreeSign k c • Y := by
    have t := mmOuter_read k K (A:=A) (B:=B) n (q+1) (mmNext K i) j g' dh v
    rw [congrArg (degreeSign k) e₀] at t
    exact t
  have hLW : L W = degreeSign k c • Z := by
    have t := mmOuter_read k K (A:=A) (B:=B) n (q+1) (mmNext K i) (mmNext K j) g' h' v'
    rw [congrArg (degreeSign k) e₀, mmJoin_shift K q i j g h] at t
    exact t
  have hDO : internalN k K A (n+1) B (q+1) (O z) =
      degreeSign k c • U + (degreeSign k c * degreeSign k (b+c-1)) • Z := by
    rw [hO, map_smul, hD₁, smul_add, smul_smul]
  have hOD : O' (internalN k K A (n+2) B q z) =
      degreeSign k (c+1) • X + ((s * degreeSign k c) • Y +
        ((s * degreeSign k (b-1)) * degreeSign k c) • Z) := by
    rw [hD₀, map_add O', hOH, map_smul O']
    change degreeSign k (c+1) • X + s • L (internalN k K A (n+1) i.1.val i.2 w) = _
    rw [hw, map_add L, hLV, map_smul L, hLW]
    simp only [smul_add, smul_smul, ← mul_assoc]
  have hNear : degreeSign k c • U + (degreeSign k (c+1) • X + (s * degreeSign k c) • Y) = 0 :=
    dmAdjacent k K (A:=A) (B:=B) n q i j g h v
  have hFar : (degreeSign k c * degreeSign k (b+c-1)) • Z +
      ((s * degreeSign k (b-1)) * degreeSign k c) • Z = 0 := by
    dsimp only [s]
    rw [← add_smul, disjoint_merge_sign_word (R:=k), zero_smul]
  change internalN k K A (n+1) B (q+1) (O z) + O' (internalN k K A (n+2) B q z) = 0
  rw [hDO, hOD]
  calc
    _ = (degreeSign k c • U + (degreeSign k (c+1) • X + (s * degreeSign k c) • Y)) +
        ((degreeSign k c * degreeSign k (b+c-1)) • Z + ((s * degreeSign k (b-1)) * degreeSign k c) • Z) := by abel
    _ = _ := by rw [hNear, hFar, add_zero]

theorem dmOuter_all (n : ℕ) (q : ℤ) :
    (internalN k K A (n+1) B (q+1)).comp (outerMergeN k K n q) +
      (outerMergeN k K n (q+1)).comp (internalN k K A (n+2) B q) = 0 := by
  classical
  let E := (internalN k K A (n+1) B (q+1)).comp (outerMergeN k K n q) +
      (outerMergeN k K n (q+1)).comp (internalN k K A (n+2) B q)
  change E = 0
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A (n+1) i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x w
  cases x with
  | up g =>
    let P := mmPush k K (A:=A) (B:=B) (n+1) q i g
    change E (P w) = 0
    have he : E.comp P = 0 := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
          (block k K A n j.1.val j.2 : Type (u+1)))
      intro j
      apply TensorProduct.ext'
      intro y v
      cases y with
      | up h =>
        change E (P (mmPush k K (A:=A) (B:=i.1.val) n i.2 j h v)) = 0
        exact dmOuter_selected k K (A:=A) (B:=B) n q i j g h v
    exact LinearMap.congr_fun he w

#print axioms dmOuter_selected
#print axioms dmOuter_all
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

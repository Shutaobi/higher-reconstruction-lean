import HigherReconstruction.DiagonalBRTVBoundedQuotientMMFarN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMMAdjacentTailN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMMInnerN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem mmSquare_selected (n : ℕ)
    (ih : ∀ (Y : BoundedCoh R) (r : ℤ),
      (mergeN k K A n Y (r+1)).comp (mergeN k K A (n+1) Y r) = 0)
    (q : ℤ) (i j : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A (n+1) j.1.val j.2 : Type (u+1))) :
    let w := mmPush k K (A:=A) (B:=i.1.val) (n+1) i.2 j h v
    let z := mmPush k K (A:=A) (B:=B) (n+2) q i g w
    mergeN k K A (n+1) B (q+1) (mergeN k K A (n+2) B q z) = 0 := by
  dsimp only
  let w := mmPush k K (A:=A) (B:=i.1.val) (n+1) i.2 j h v
  let z := mmPush k K (A:=A) (B:=B) (n+2) q i g w
  let O₀ := outerMergeN k K (A:=A) (B:=B) (n+1) q
  let O₁ := outerMergeN k K (A:=A) (B:=B) n (q+1)
  let I₀ := innerMergeSuccN k K (A:=A) (B:=B) (n+1) (mergeN k K A (n+1)) q
  let I₁ := innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) (q+1)
  let T := degreeSign k (q+1-i.2-1) • O₁
    (mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) (mmShift K q i g)
      (outerMergeN k K n i.2 w))
  have hm₀ : mergeN k K A (n+2) B q z = O₀ z + I₀ z :=
    LinearMap.congr_fun (mergeN_succ k K (A:=A) (B:=B) (n+1) q) z
  have hm₁ : mergeN k K A (n+1) B (q+1) = O₁ + I₁ :=
    mergeN_succ k K (A:=A) (B:=B) n (q+1)
  have hs : mergeN k K A (n+2) B q z - O₀ z = I₀ z := by
    rw [hm₀]
    abel
  have hc : I₁ (O₀ z) + O₁ (I₀ z) = T := by
    have H := mmCross_reduce_adjacent k K (A:=A) (B:=B) n q i j g h v
    change I₁ (O₀ z) + O₁ (mergeN k K A (n+2) B q z - O₀ z) = T at H
    rw [hs] at H
    exact H
  have ha : O₁ (O₀ z) + T = 0 := mmAdjacent_tail_linear k K (A:=A) (B:=B) n q i j g h v
  have hii : I₁ (I₀ z) = 0 := mmInner_twice_zero k K (A:=A) (B:=B) n ih q i g w
  change mergeN k K A (n+1) B (q+1) (mergeN k K A (n+2) B q z) = 0
  rw [hm₀, hm₁, LinearMap.add_apply, map_add O₁, map_add I₁]
  calc
    _ = (O₁ (O₀ z) + (I₁ (O₀ z) + O₁ (I₀ z))) + I₁ (I₀ z) := by abel
    _ = _ := by rw [hc, ha, hii, add_zero]

theorem mergeN_square_succ (n : ℕ)
    (ih : ∀ (Y : BoundedCoh R) (r : ℤ),
      (mergeN k K A n Y (r+1)).comp (mergeN k K A (n+1) Y r) = 0)
    (q : ℤ) : (mergeN k K A (n+1) B (q+1)).comp (mergeN k K A (n+2) B q) = 0 := by
  classical
  let S := (mergeN k K A (n+1) B (q+1)).comp (mergeN k K A (n+2) B q)
  change S = 0
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A (n+2) i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x w
  cases x with
  | up g =>
    let P := mmPush k K (A:=A) (B:=B) (n+2) q i g
    change S (P w) = 0
    have hs : S.comp P = 0 := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 i.1.val (i.2+1-j.2) : Type (u+1)) ⊗[k]
          (block k K A (n+1) j.1.val j.2 : Type (u+1)))
      intro j
      apply TensorProduct.ext'
      intro y v
      cases y with
      | up h =>
        change S (P (mmPush k K (A:=A) (B:=i.1.val) (n+1) i.2 j h v)) = 0
        exact mmSquare_selected k K (A:=A) (B:=B) n ih q i j g h v
    exact LinearMap.congr_fun hs w

theorem mergeN_square (A : BoundedCoh R) (n : ℕ) :
    ∀ (X : BoundedCoh R) (q : ℤ),
      (mergeN k K A n X (q+1)).comp (mergeN k K A (n+1) X q) = 0 := by
  induction n with
  | zero =>
    intro X q
    exact mergeN_square_base k K (A:=A) (B:=X) q
  | succ n ih =>
    intro X q
    exact mergeN_square_succ k K (A:=A) (B:=X) n ih q

#print axioms mmSquare_selected
#print axioms mergeN_square_succ
#print axioms mergeN_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

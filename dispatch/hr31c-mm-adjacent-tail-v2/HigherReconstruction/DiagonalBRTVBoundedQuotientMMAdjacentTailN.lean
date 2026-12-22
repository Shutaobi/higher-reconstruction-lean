import HigherReconstruction.DiagonalBRTVBoundedQuotientMMAdjacentN
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
theorem mmAdjacent_tail_linear (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A (n+1) j.1.val j.2 : Type (u+1))) :
    let w := mmPush k K (n+1) i.2 j h v
    let z := mmPush k K (n+2) q i g w
    outerMergeN k K n (q+1) (outerMergeN k K (n+1) q z) +
      degreeSign k (q+1-i.2-1) • outerMergeN k K n (q+1)
        (mmPush k K (n+1) (q+1) (mmNext K i) (mmShift K q i g) (outerMergeN k K n i.2 w)) = 0 := by
  classical
  dsimp only
  let W := mmPush k K (A:=A) (B:=i.1.val) (n+1) i.2 j h
  let P := mmPush k K (A:=A) (B:=B) (n+2) q i g
  let P' := mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) (mmShift K q i g)
  let O₀ := outerMergeN k K (A:=A) (B:=B) (n+1) q
  let O₁ := outerMergeN k K (A:=A) (B:=B) n (q+1)
  let O' := outerMergeN k K (A:=A) (B:=i.1.val) n i.2
  let S := (O₁.comp (O₀.comp (P.comp W))) +
    degreeSign k (q+1-i.2-1) • (O₁.comp (P'.comp (O'.comp W)))
  have hs : S = 0 := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun l : OneIdx K =>
        (block k K l.1.val 0 j.1.val (j.2+1-l.2) : Type (u+1)) ⊗[k]
          (block k K A n l.1.val l.2 : Type (u+1)))
    intro l
    apply TensorProduct.ext'
    intro x y
    cases x with
    | up f =>
      change S (mmPush k K (A:=A) (B:=j.1.val) n j.2 l f y) = 0
      exact mmAdjacent_nested k K (A:=A) (B:=B) n q i j l g h f y
  exact LinearMap.congr_fun hs v
#print axioms mmAdjacent_tail_linear
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

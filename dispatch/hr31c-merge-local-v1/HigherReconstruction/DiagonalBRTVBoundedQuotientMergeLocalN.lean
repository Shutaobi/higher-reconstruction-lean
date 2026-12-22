import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeN
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
abbrev mmNext (i : OneIdx K) : OneIdx K := (i.1,i.2+1)
def mmShift (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    Homogeneous i.1.val B ((q+1)+1-(mmNext K i).2) :=
  regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
def mmJoin (q : ℤ) (i j : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) : Homogeneous j.1.val B ((q+1)+1-j.2) :=
  regrade (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)
def mmPush (n : ℕ) (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    (block k K A n i.1.val i.2 : Type (u+1)) →ₗ[k] (block k K A (n+1) B q : Type (u+1)) :=
  (layerIn k K (A:=A) (B:=B) n q i).comp (TensorProduct.mk k _ _ (ULift.up g))
theorem mmOuter_read (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    outerMergeN k K n q (mmPush k K (n+1) q i g (mmPush k K n i.2 j h v)) =
      degreeSign k (q+1-i.2) • mmPush k K n (q+1) j (mmJoin K q i j g h) v :=
  outerMergeN_read k K (A:=A) (B:=B) n q i j g h v
theorem mmMerge_shell (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (w : (block k K A (n+1) i.1.val i.2 : Type (u+1))) :
    mergeN k K A (n+1) B q (mmPush k K (n+1) q i g w) =
      outerMergeN k K n q (mmPush k K (n+1) q i g w) +
      degreeSign k (q+1-i.2-1) • mmPush k K n (q+1) (mmNext K i) (mmShift K q i g)
        (mergeN k K A n i.1.val i.2 w) := by
  rw [mergeN_succ k K (A:=A) (B:=B) n q, LinearMap.add_apply]
  exact congrArg (fun x => outerMergeN k K n q (mmPush k K (n+1) q i g w) + x)
    (innerMergeSuccN_read k K (A:=A) (B:=B) n (mergeN k K A n) q i g w)
theorem mmMerge_pair (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    mergeN k K A (n+1) B q (mmPush k K (n+1) q i g (mmPush k K n i.2 j h v)) =
      degreeSign k (q+1-i.2) • mmPush k K n (q+1) j (mmJoin K q i j g h) v +
      degreeSign k (q+1-i.2-1) • mmPush k K n (q+1) (mmNext K i) (mmShift K q i g)
        (mergeN k K A n i.1.val i.2 (mmPush k K n i.2 j h v)) := by
  have hh := mmMerge_shell k K (A:=A) (B:=B) n q i g (mmPush k K n i.2 j h v)
  rw [mmOuter_read k K (A:=A) (B:=B) n q i j g h v] at hh
  exact hh
#print axioms mmPush
#print axioms mmOuter_read
#print axioms mmMerge_shell
#print axioms mmMerge_pair
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

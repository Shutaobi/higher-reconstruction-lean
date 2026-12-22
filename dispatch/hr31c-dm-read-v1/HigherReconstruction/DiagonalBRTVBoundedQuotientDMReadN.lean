import HigherReconstruction.DiagonalBRTVBoundedQuotientDMAdjacentN
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem dmPush_D (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    internalN k K A (n+1) B q (mmPush k K (A:=A) (B:=B) n q i g v) =
      mmPush k K (A:=A) (B:=B) n (q+1) i (dmDelta K q i g) v +
      degreeSign k (q+1-i.2-1) • mmPush k K (A:=A) (B:=B) n (q+1) (mmNext K i) (mmShift K q i g)
        (internalN k K A n i.1.val i.2 v) :=
  internalSucc_read k K (A:=A) (B:=B) n (internalN k K A n) q i g v
theorem dmPush_Minner (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (w : (block k K A (n+1) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K n (mergeN k K A n) q (mmPush k K (A:=A) (B:=B) (n+1) q i g w) =
      degreeSign k (q+1-i.2-1) • mmPush k K (A:=A) (B:=B) n (q+1) (mmNext K i) (mmShift K q i g)
        (mergeN k K A n i.1.val i.2 w) :=
  innerMergeSuccN_read k K (A:=A) (B:=B) n (mergeN k K A n) q i g w
#print axioms dmPush_D
#print axioms dmPush_Minner
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end

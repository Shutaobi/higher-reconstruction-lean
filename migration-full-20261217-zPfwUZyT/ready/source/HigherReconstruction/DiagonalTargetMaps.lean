import HigherReconstruction.DiagonalTargetLift
import HigherReconstruction.DiagonalRightProbe
import HigherReconstruction.DiagonalPairData

/-!
# Postcomposition on actual Hom complexes of finite rank factorizations
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

abbrev Maps (U V : Probe (R k I) p) := hom U.obj V.obj

def idMap (U : Probe (R k I) p) : (Maps U U).X 0 :=
  (source (R k I) p).unit U

def differential (U : Probe (R k I) p) : (Maps U U).X 1 := ⟨U.obj.D,U.obj.homogeneous⟩

theorem closed_id (U : Probe (R k I) p) : (Maps U U).d 0 (idMap U) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [hom_apply]
  change U.obj.D x - twist 0 (U.obj.D x) = 0
  rw [twist,if_pos (by decide),sub_self]

def product (e : n+m=r) := pull U.obj V.obj L.obj n m r e

theorem product_val (e : n+m=r) (f : (Maps U V).X m) (g : (Maps V L).X n)
    (x : U.space) :
    (product (U:=U) (V:=V) (L:=L) e f g).val x = g.val (f.val x) := rfl

theorem product_d (e : n+m=r) (f : (Maps U V).X m) (g : (Maps V L).X n)
    (hf : (Maps U V).d m f = 0) :
    (Maps U L).d r (product e f g) =
      product (show (n+1)+m=r+1 by omega) f ((Maps V L).d n g) := by
  subst r
  rw [product,pull_d,hf,map_zero,LinearMap.zero_apply]
  unfold twist
  split <;> simp only [neg_zero,add_zero] <;> rfl

def NullAt (L : Probe (R k I) p) : Prop := ∀ i : I, Nonempty (Kills L.obj (X i))

namespace NullAt
variable (h : NullAt L)

def H (h : NullAt L) (i : I) : Kills L.obj (X i) := (h i).some

def post (h : NullAt L) (U : Probe (R k I) p) (i : I) (n : ℤ) :
    (Maps U L).X (n+1) →ₗ[R k I] (Maps U L).X n :=
  (product (U:=U) (V:=L) (L:=L) (show (-1:ℤ)+(n+1)=n by omega)).flip
    ⟨(h.H i).H,by
      intro a x hx
      rw [← sub_eq_add_neg]
      exact (h.H i).degree _ _ hx⟩

def nulls (h : NullAt L) (U : Probe (R k I) p) : Nulls (Maps U L) where
  H := h.post U
  cancel i n z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ((Maps U L).d n (h.post U i n z)).val x +
      (h.H i).H (((Maps U L).d (n+1) z).val x) = (X i : R k I) • z.val x
    rw [hom_apply,hom_apply]
    exact DiagonalPoint.cancel L.obj.D (h.H i).H n (z.val x) (z.val (U.obj.D x)) _
      ((h.H i).eqn (z.val x))

def system (h : NullAt L) (r : B → ℤ) (f : ∀ i, (Maps L K).X (r i))
    (hf : ∀ i, (Maps L K).d (r i) (f i) = 0) :
    Collection (Maps L L) (Maps K L) B (-1) where
  y := h.nulls L
  x := h.nulls K
  deg i := -(r i)
  F i := product (show -(r i)+r i = -1+1 by omega) (f i)
  G i := product (show -(r i)+1+r i = -1+1+1 by omega) (f i)
  chain i g := product_d _ (f i) g (hf i)
  natural _ _ _ := rfl

#print axioms product_d
#print axioms nulls
#print axioms system
end NullAt
end HigherReconstruction.PointRecovery
end

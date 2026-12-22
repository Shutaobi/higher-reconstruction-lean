import HigherReconstruction.HHBarCharUpperCompositions
import HigherReconstruction.HHBarCharUpperProduct

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

variable {f : Ar U V 0} (hf : (H U V).d 0 f=0)

/-- The entire off-diagonal component, with its commutator term. -/
def matrix : Cochain.{u,u} A := Bridge.box (post U hf) (pre V hf)

theorem up_raw (x : Ar U V n) :
    (Bridge.up (H U V) n x).val = x.val := by
  have l (r : ℤ) (e : n=r) :
      ((show Ar U V n ≃ₗ[A] Ar U V r from e ▸ LinearEquiv.refl A (Ar U V n)) x).val = x.val := by
    subst r; rfl
  exact l _ (by omega)

theorem raw_at (e : i+1=n) (x : Ar U V i) :
    (atD (H U V) i n e x).val = raw U.obj V.obj i x.val := by
  subst n
  rfl

theorem block_d (x : T U V n) (v : U.space) :
    ((matrix hf).d n x).2.2.val v =
    f.val (x.1.val v) - x.2.1.val (f.val v) -
      (V.obj.D (x.2.2.val v) - twist (n-1) (x.2.2.val (U.obj.D v))) := by
  change (Bridge.up (H U V) n (op (zero_add n) f x.1 -
    op (add_zero n) x.2.1 f - atD (H U V) (n-1) n _ x.2.2)).val v = _
  rw [up_raw,Submodule.coe_sub,raw_at,LinearMap.sub_apply,raw_apply]
  rfl

theorem ff_d (x : T U V n) (v : U.space) :
    ((matrix hf).d n x).1.val v = U.obj.D (x.1.val v) - twist n (x.1.val (U.obj.D v)) :=
  hom_apply _ _ _ _ _

theorem ss_d (x : T U V n) (v : V.space) :
    ((matrix hf).d n x).2.1.val v = V.obj.D (x.2.1.val v) - twist n (x.2.1.val (V.obj.D v)) :=
  hom_apply _ _ _ _ _

theorem ff (e : i+j=n) (x : T U V i) (y : T U V j) (v : U.space) :
    (prod e x y).1.val v = x.1.val (y.1.val v) := rfl

theorem ss (e : i+j=n) (x : T U V i) (y : T U V j) (v : V.space) :
    (prod e x y).2.1.val v = x.2.1.val (y.2.1.val v) := rfl

theorem minus_sign {B : Type*} [AddCommGroup B] (i : ℤ) (x : B) :
    twist (i-1) x = -twist i x := by
  rw [show i-1=i+(-1) by omega,twist_sum]
  unfold twist
  split <;> simp

theorem unit_d : (matrix hf).d 0 (unit U V) = 0 := by
  refine Prod.ext (idP_closed U) (Prod.ext (idP_closed V) ?_)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [block_d]
  change f.val v - f.val v - (V.obj.D 0 - twist _ (0 : V.space)) = 0
  rw [map_zero,twist_zero,sub_zero,sub_zero,sub_self]

#print axioms matrix
#print axioms block_d
#print axioms unit_d


end Characteristic.Upper
end HigherReconstruction

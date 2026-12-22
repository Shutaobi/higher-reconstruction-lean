import HigherReconstruction.HHBarCharUpperRetract

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! Closed homogeneous splittings give honest summands in the
graded category. The order is point → summand → point. -/
variable (U V : Probe A p)
structure Piece where
  n : ℤ
  x : Ar U V n
  y : Ar V U (-n)
  dx : (H U V).d n x=0
  dy : (H V U).d (-n) y=0
  back : op (add_neg_cancel n) x y = idP V

namespace Piece
variable {U V}
def projector (P : Piece U V) : Ar U U 0 := op (neg_add_cancel P.n) P.y P.x

theorem via (P : Piece U V) (u : V.space) : P.x.val (P.y.val u) = u :=
  DFunLike.congr_fun (congrArg Subtype.val P.back) u

theorem orthogonal (P Q : Piece U V)
    (h : op (zero_add 0) P.projector Q.projector = 0) :
    op rfl P.x Q.y = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  have e := DFunLike.congr_fun (congrArg Subtype.val h) (Q.y.val u)
  change P.y.val (P.x.val (Q.y.val (Q.x.val (Q.y.val u)))) = 0 at e
  rw [Q.via] at e
  have r := congrArg P.x.val e
  rw [P.via,map_zero] at r
  exact r

theorem closed_product (a : Ar V W i) (b : Ar U V j)
    (ha : (H V W).d i a=0) (hb : (H U V).d j b=0) (e : i+j=n) :
    (H U W).d n (op e a b)=0 := by
  rw [op_d,ha,hb,map_zero,LinearMap.zero_apply,map_zero,twist_zero,add_zero]

variable (S : Retract V U)
def move (x : Ar U U i) (y : Ar U U (-i))
    (hx : (H U U).d i x=0) (hy : (H U U).d (-i) y=0)
    (e : op (add_neg_cancel i) x y = S.proj) : Piece U V where
  n := i
  x := op (zero_add i) S.out x
  y := op (add_zero (-i)) y S.inn
  dx := closed_product _ _ S.do' hx (zero_add i)
  dy := closed_product _ _ hy S.di (add_zero _)
  back := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change S.out.val ((op (add_neg_cancel i) x y).val (S.inn.val u)) = u
    rw [e,S.proj_value,S.back_value,S.back_value]

theorem move_proj (x : Ar U U i) (y : Ar U U (-i))
    (hx : (H U U).d i x=0) (hy : (H U U).d (-i) y=0)
    (e : op (add_neg_cancel i) x y = S.proj) (f : op (zero_add i) S.proj x = x) :
    (move S x y hx hy e).projector = op (neg_add_cancel i) y x := by
  change op (neg_add_cancel i) y (op (zero_add i) S.proj x) = _
  rw [f]

#print axioms orthogonal
#print axioms move_proj
end Piece


end Characteristic.Upper
end HigherReconstruction

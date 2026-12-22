import HigherReconstruction.D5GeoDGPath
import HigherReconstruction.D5GeoPeriodMark

/-!
Transport a specified period, its inverse and its centrality, and a
degree-zero marking. The period is supplied separately from the mark.
No effect in any degree is inferred from an unmarked ordinary isomorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic
universe u
variable {K : Type u} [Field K] {A B C : AlgebraDG K} {i j k : ℤ}

namespace Graded

variable (g : Graded A B)

def send {i : ℤ} (a : Cy A i) : Cy B i :=
  Function.surjInv (cls_surj B i) (g.g i (cls A i a))

theorem send_class (x : Cy A i) :
    cls B i (g.send x) = g.g i (cls A i x) :=
  Function.surjInv_eq (cls_surj B i) (g.g i (cls A i x))

theorem send_inverse (x : Cy A i) (y : Cy A j) (e : i+j=0)
    (h : ∃ z ∈ A.W (-1), A.d z = x.val*y.val-1) :
    ∃ z ∈ B.W (-1), B.d z = (g.send x).val*(g.send y).val-1 := by
  have t : cls B 0 (product (g.send x) (g.send y) e)=cls B 0 (unitCy B) := by
    rw [← multiply_cls,send_class,send_class,← g.mul,multiply_cls,product_one x y e h,g.one]
  exact (cls_eq _ _).mp t

variable (p : Period A)

theorem central_product (x : Cy A i) :
    multiply (cls A 2 p.x) (cls A i x) (add_comm 2 i) =
      multiply (cls A i x) (cls A 2 p.x) rfl := by
  rw [multiply_cls,multiply_cls,cls_eq,show i+2-1=i+1 by omega]
  exact p.central i x

theorem send_central (y : Cy B i) :
    ∃ z ∈ B.W (i+1), B.d z = (g.send p.x).val*y.val-y.val*(g.send p.x).val := by
  obtain ⟨a,ha⟩ := (g.g i).surjective (cls B i y)
  obtain ⟨x,rfl⟩ := cls_surj A i a
  have t : cls B (i+2) (product (g.send p.x) y (add_comm 2 i)) =
      cls B (i+2) (product y (g.send p.x) rfl) := by
    rw [← multiply_cls,← multiply_cls,send_class,← ha,← g.mul,← g.mul,central_product]
  have r := (cls_eq _ _).mp t
  rw [show i+2-1=i+1 by omega] at r
  exact r

def period : Period B where
  x := g.send p.x
  y := g.send p.y
  xy := g.send_inverse p.x p.y rfl p.xy
  yx := g.send_inverse p.y p.x rfl p.yx
  central _ := g.send_central p

theorem period_x : cls B 2 (g.period p).x = g.g 2 (cls A 2 p.x) :=
  g.send_class p.x

theorem period_y : cls B (-2) (g.period p).y = g.g (-2) (cls A (-2) p.y) :=
  g.send_class p.y

variable {R : Type u} [Ring R] [Algebra K R] (m : Mark A R)

theorem mark_mul (x y : H A 0) :
    m.label (multiply x y rfl) = m.label x*m.label y := by
  obtain ⟨a,rfl⟩ := cls_surj A 0 x
  obtain ⟨b,rfl⟩ := cls_surj A 0 y
  rw [multiply_cls,m.mul]

def mark : Mark B R where
  label := (g.g 0).symm.trans m.label
  one := by rw [LinearEquiv.trans_apply,← g.one,LinearEquiv.symm_apply_apply,m.one]
  mul x y := by
    change m.label (g.symm.g 0 (cls B 0 (product x y rfl)))=_
    rw [← multiply_cls,g.symm.mul,mark_mul]
    rfl

theorem mark_apply (x : H A 0) : (g.mark m).label (g.g 0 x)=m.label x := by
  change m.label ((g.g 0).symm (g.g 0 x))=m.label x
  rw [LinearEquiv.symm_apply_apply]


end Graded
end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry

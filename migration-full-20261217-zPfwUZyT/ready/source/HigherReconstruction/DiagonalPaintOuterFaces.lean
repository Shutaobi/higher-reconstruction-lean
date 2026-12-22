import HigherReconstruction.DiagonalPaintExtend
import HigherReconstruction.DiagonalPaintPure

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

namespace Palette
variable (R : Palette B W t)
variable (c : Walk.Cycle B 0)
local notation "F₀" => R.terms c

theorem enc_slot (v : Walk B y z) (u : Walk B x m)
    (e : v.deg+(p-1+u.deg)+0=n) (a : (B.hom m y).X p) :
    R.enc x z n (Walk.Slot c.terms v u e a) =
      ev F₀ z (R.path v ++ (R.enc m y p a,m)::R.path u) := by
  rw [Walk.Slot,R.value_at,← R.terms_eval,path_append,path_cons]

theorem enc_front (u : Walk B x y) (e : u.deg+0+1=n) :
    R.enc x y n (Walk.front c.terms u e) = Prism.front D (-1) F₀ (R.path u) := by
  cases u with
  | nil => rw [Walk.front_nil,map_zero];rfl
  | @cons j l p a u =>
    rw [Walk.front_cons,twist_as_sign (k:=k),zero_mul,sign_zero,one_smul,
      R.mul,R.value_at,← R.terms_eval,path_cons,Prism.front,theta_grade _ (R.grade a),
      neg_add_cancel,zero_mul,sign_zero,one_smul]

theorem enc_final (v : Walk B y z) (a : (B.hom x y).X p)
    (e : v.deg+(p-1+0)+0+1=n) :
    R.enc x z n (Walk.finalFace c.terms v a e) =
      -Prism.back D F₀ z (R.path v ++ [(R.enc x y p a,x)]) := by
  have h : Grade g (v.deg-1) (R.value c v) := R.grade _
  rw [Walk.finalFace,map_neg,twist_as_sign (k:=k),map_smul,R.mul,R.value_at,
    back_last,R.terms_eval,theta_grade _ h,sub_add_cancel,one_mul,add_zero,
    map_smul,LinearMap.smul_apply]

#print axioms enc_front
#print axioms enc_final

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

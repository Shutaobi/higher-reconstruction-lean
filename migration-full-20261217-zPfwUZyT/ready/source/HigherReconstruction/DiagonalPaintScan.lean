import HigherReconstruction.DiagonalPaintInnerFaces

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

def interior (v : Walk B y z) (u : Walk B x y) :=
  koszulSign k v.deg • (inside W false y (R.prior c v) (R.path u) +
    t • inside W true y (R.prior c v) (R.path u))

theorem scan_nonempty (v : Walk B y z) (a : (B.hom m y).X p) (u : Walk B x m)
    (e : v.deg+(p-1+u.deg)+0+1=n) :
    R.enc x z n (Walk.scan c.terms v (.cons a u) e) =
      R.interior c v (.cons a u) -
        Prism.back D F₀ z (R.path v ++ R.path (.cons a u)) := by
  induction u generalizing y p with
  | nil =>
    rw [Walk.scan_cons,map_add,map_add,R.enc_unary,Walk.following_nil,R.enc_final,
      Walk.scan_nil,map_zero,interior,path_cons,path_nil,inside_cons,inside_cons]
    simp only [Bool.false_eq_true,if_false,if_true,inside,add_zero]
    rw [sub_eq_add_neg]
  | @cons i j q b u ih =>
    rw [Walk.scan_cons,map_add,map_add,R.enc_unary,Walk.following_cons,R.enc_binary,ih,
      interior,interior,Walk.deg_append,Walk.deg_cons,Walk.deg_nil,add_zero,koszulSign_add,
      mul_smul,path_append]
    simp only [path_cons,path_nil,List.append_assoc,List.cons_append,List.nil_append]
    rw [inside_cons W false y,inside_cons W true y]
    simp only [Bool.false_eq_true,if_false,if_true,add_zero]
    rw [R.cross_one,R.cross_one]
    simp only [smul_add,smul_comm t (koszulSign k (p-1))]
    abel

theorem enc_scan (u : Walk B x y) (e : 0+u.deg+0+1=n) :
    R.enc x y n (Walk.scan c.terms (.nil y) u e) =
    inside W false y (ev F₀ y) (R.path u) + t • inside W true y (ev F₀ y) (R.path u) -
      Prism.back D F₀ y (R.path u) := by
  cases u with
  | nil =>
    rw [Walk.scan_nil,map_zero,path_nil]
    simp [inside,Prism.back]
  | cons a u =>
    rw [R.scan_nonempty,interior,Walk.deg_nil,sign_zero,one_smul];rfl

#print axioms scan_nonempty
#print axioms enc_scan

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

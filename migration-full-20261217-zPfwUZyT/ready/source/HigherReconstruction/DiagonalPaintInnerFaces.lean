import HigherReconstruction.DiagonalPaintOuterFaces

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

def prior (v : Walk B y z) (w : Prism.Path k A) := ev F₀ z (R.path v ++ w)

theorem prior_lin (v : Walk B y z) (w : Prism.Path k A) (j : Bool) :
    Lin (fun a => R.prior c v ((a,j)::w)) :=
  ev_slots F₀ z (R.path v) w j

theorem enc_unary (v : Walk B y z) (a : (B.hom m y).X p) (u : Walk B x m)
    (e : v.deg+(p-1+u.deg)+0+1=n) :
    R.enc x z n (Walk.inside c.terms v a u e) =
      koszulSign k v.deg •
        (-R.prior c v ((D.d (R.enc m y p a),m)::R.path u) +
         t • (-R.prior c v ((W.shear y m (R.enc m y p a),m)::R.path u))) := by
  rw [Walk.inside,map_neg,twist_as_sign (k:=k),map_smul,R.enc_slot,R.deriv,add_zero]
  change -(koszulSign k v.deg • R.prior c v ((_,m)::R.path u)) = _
  rw [(R.prior_lin c v (R.path u) m).add,(R.prior_lin c v (R.path u) m).smul,
    smul_neg,← neg_add,smul_neg]

theorem enc_binary (v : Walk B y z) (a : (B.hom m y).X p) (b : (B.hom x m).X q)
    {d : Bool} (u : Walk B d x) (e : v.deg+(p-1+(q-1+u.deg))+0+1=n) :
    R.enc d z n (Walk.collapse c.terms v a b u e) =
      koszulSign k v.deg • R.prior c v
        ((D.mul (parityX g (R.enc m y p a)) (R.enc x m q b),x)::R.path u) := by
  rw [Walk.collapse,twist_as_sign (k:=k),map_smul,R.enc_slot,R.mul,
    parityX_grade (R.grade a),map_smul,LinearMap.smul_apply,add_zero,koszulSign_add,
    mul_smul,(R.prior_lin c v (R.path u) x).smul];rfl

theorem cross_one (v : Walk B y z) (a : (B.hom m y).X p)
    (s : Bool) (w : Prism.Path k A) :
    inside W s m (fun u => R.prior c v ((parityX g (R.enc m y p a),m)::u)) w =
    koszulSign k (p-1) • inside W s m
      (R.prior c (v.append (.cons a (.nil m)))) w := by
  have e : R.prior c (v.append (.cons a (.nil m))) =
      fun u => R.prior c v ((R.enc m y p a,m)::u) := by
    funext u
    rw [prior,path_append,path_cons,path_nil,List.append_assoc];rfl
  rw [e,parityX_grade (R.grade a)]
  exact (inside_lin W s m w (fun b u => R.prior c v ((b,m)::u))
    (fun u => R.prior_lin c v u m)).smul _ _

#print axioms enc_unary
#print axioms enc_binary
#print axioms cross_one

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

import HigherReconstruction.DiagonalPaintScan
import HigherReconstruction.DiagonalCrossPair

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

theorem scalar (u : Walk B x y) :
    D.d (ev F₀ y (R.path u)) =
      inside W false y (ev F₀ y) (R.path u) + Prism.front D (-1) F₀ (R.path u) -
       Prism.back D F₀ y (R.path u) - t • shifted W (-1) F₀ y (R.path u) := by
  have a := R.deriv (i:=x) (j:=y) (c.terms u (add_zero _))
  rw [c.cycle,Walk.rhs,map_add,R.enc_front,R.enc_scan,R.value_at,← R.terms_eval] at a
  rw [shifted,path_stop,neg_add_cancel,sign_zero,one_smul,smul_sub]
  rw [← sub_eq_iff_eq_add.mpr a]
  abel

def cocycle : Crossing.Two.Cocycle W t where
  paths := F₀
  grade i s {_ _} h := R.terms_grade c i s h
  scalar i := pure_suffices W t F₀ i (by
    intro w hw
    obtain ⟨x,u,rfl⟩ := R.exists_word i w hw
    exact R.scalar c u)

#print axioms scalar
#print axioms cocycle

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

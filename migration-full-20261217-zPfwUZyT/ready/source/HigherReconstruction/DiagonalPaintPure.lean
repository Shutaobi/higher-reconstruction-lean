import HigherReconstruction.DiagonalPaintOuter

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


/-- Homogeneous basis paths suffice to check the full two-color
identity, with no boundedness of the dg category or finiteness of
the homogeneous basis assumed. -/
theorem pure_suffices (W : Prism.Odd D) (t : k) (F : Prism.Family k A)
    (i : Bool)
    (h : ∀ w, Pure w → D.d (ev F i w) =
      inside W false i (ev F i) w + Prism.front D (-1) F w -
        Prism.back D F i w - t • shifted W (-1) F i w) (w : Prism.Path k A) :
    D.d (ev F i w) = koszulSign k ((-1:ℤ)+1) • inside W false i (ev F i) w +
      koszulSign k ((-1:ℤ)+1) • Prism.front D (-1) F w - Prism.back D F i w -
      t • shifted W (-1) F i w := by
  rw [neg_add_cancel,sign_zero,one_smul,one_smul]
  refine Slots.ext (f:=fun w => D.d (ev F i w))
    (h:=fun w => inside W false i (ev F i) w + Prism.front D (-1) F w -
        Prism.back D F i w - t • shifted W (-1) F i w) ?_ ?_ h _
  · exact fun u v j => (lin D.d).comp (ev_slots F i u v j)
  · intro u v j
    exact (((inside_slots W false i (ev_slots F i) u v j).plus
      (front_slots F D (-1) u v j)).sub
      (back_slots F D i u v j)).sub ((shifted_slots F W (-1) i u v j).scale t)

#print axioms pure_suffices
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

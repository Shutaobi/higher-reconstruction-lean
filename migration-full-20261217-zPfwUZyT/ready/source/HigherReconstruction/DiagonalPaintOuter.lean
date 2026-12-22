import HigherReconstruction.DiagonalPaintInside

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


variable (F : Prism.Family k A)
theorem front_slots (D : RawDG k g) (p : ℤ) : Slots (Prism.front D p F) := by
  intro u v i
  cases u with
  | nil => exact (lin (D.mul.flip (ev F i v))).comp (lin (θ g (p+1)))
  | cons a u =>
    rcases a with ⟨b,j⟩
    exact (lin (D.mul (θ g (p+1) b))).comp (ev_slots F j u v i)

theorem back_last (D : RawDG k g) (i : Bool) (v : Prism.Path k A) (a : L k A × Bool) :
    Prism.back D F i (v++[a]) = D.mul (θ g 1 (ev F i v)) a.1 := by
  cases v with
  | nil => rfl
  | cons x v =>
    rw [List.cons_append,Prism.back,List.dropLast_cons_of_ne_nil (by simp)]
    simp

theorem back_slots (D : RawDG k g) (i : Bool) : Slots (Prism.back D F i) := by
  intro u v j
  cases v using List.reverseRecOn with
  | nil =>
    simp only [back_last]
    exact lin (D.mul (θ g 1 (ev F i u)))
  | append_singleton v a =>
    have e (x : L k A) : u++(x,j)::(v++[a]) = (u++(x,j)::v)++[a] := by simp
    simp only [e,back_last]
    exact (lin (D.mul.flip a.1)).comp ((lin (θ g 1)).comp (ev_slots F i u v j))

theorem stop_append (i : Bool) (u v : Prism.Path k A) :
    stop i (u++v) = stop (stop i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih => exact ih _

theorem shifted_slots (W : Prism.Odd D) (p : ℤ) (i : Bool) :
    Slots (shifted W p F i) := by
  intro u v j
  unfold shifted
  apply Lin.sub
  · simp only [stop_append,stop]
    exact (shear_lin W i (stop j v)).comp (ev_slots F i u v j)
  · exact (inside_slots W true i (ev_slots F i) u v j).scale _

#print axioms front_slots
#print axioms back_slots
#print axioms shifted_slots
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end

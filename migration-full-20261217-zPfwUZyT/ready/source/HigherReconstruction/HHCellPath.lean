import HigherReconstruction.HHCellProjective
import HigherReconstruction.HHCellStep

/-!
# A finite path of explicit dg cones

Every step adjoins an actual generator in degree j using a cycle of
degree j+1. Allowed degrees are d-1 through -1 for final cutoff d.
The last term is acyclic from d on. This is an inductive predicate,
not a recursively assumed sequence or a boundedness oracle.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

inductive Path (P : DGSide M Q) (d : ℤ) :
    {X : Type u} → [_a : AddCommGroup X] → [_m : Module k X] → Target P X → Prop where
  | stop {X : Type u} [AddCommGroup X] [Module k X]
      (V : Target P X) (ex : ExactFrom V d) : Path P d V
  | next {X : Type u} [AddCommGroup X] [Module k X] {V : Target P X} {j : ℤ}
      (a : Cell V j) (lo : d-1 ≤ j) (hi : j < 0) (path : Path P d a.cone) : Path P d V

theorem Path.detected {V : Target P X} (W : RightAct k R T) (p : ℤ)
    (path : Path P (-p) V) (sep : Separated V) (kp : V.KProjective) :
    Detected V W p := by
  induction path with
  | stop U h => exact ⟨∅,detects_nil U W p sep h kp⟩
  | next a _ _ _ ih => exact a.detected (ih (a.separated sep) (a.kprojective kp))

end
end HigherReconstruction.HHCells

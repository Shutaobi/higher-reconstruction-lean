import HigherReconstruction.LCAnchor

/-! The same marked comparison at both source and target of a dg path. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open HHPrimitive HHPrimitive.COS
open scoped Classical
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5250
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) (i : Slot.{u})


open HHPrimitive.Anchor
variable {X : Live k} (Q : Frame X) (p : COS.Zigzag X.val (S.liveEnd i).val)

open HHPrimitive.Anchor.Local
variable (m : Ops k S.labels.Label) (s : Ops k Q.I)

structure Course where
  G : ∀ V : Live k, Frame V
  path : Transfers G (X:=X) (Y:=S.liveEnd i) p
  start : Port Q (G X)
  stop : Port (G (S.liveEnd i)) (S.endFrame i m)

variable (C : S.Course i Q p m)
def adm : AnchoredArrow k S.labels.Label Q.I S.matrixIncidence i :=
  S.linked i Q p m s C.G C.path C.start C.stop

theorem adm_valid (obj : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (src : ContactDescent.Small.Minimal Q.wt s) (ds : Q.d = insertionBar Q.wt s) :
    (S.adm i Q p m s C).Valid S.labels.degree Q.wt ∧
      Strict Q.unit (S.unitCut i) (S.adm i Q p m s C).arrow :=
  S.linked_valid i Q p m s C.G C.path C.start C.stop src ds (obj.two_corners i i).1

theorem adm_at (j : Q.I) :
    (S.adm i Q p m s C).arrow [j] = S.selected i Q p (Finsupp.single j 1) := by
  rw [← unary_single (S.adm i Q p m s C).arrow j]
  exact LinearMap.congr_fun (S.packet_first i Q p m s (between C.path C.start C.stop)) _

#print axioms Course
#print axioms adm
#print axioms adm_valid
#print axioms adm_at
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

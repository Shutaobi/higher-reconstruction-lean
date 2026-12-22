import HigherReconstruction.LASteps

/-! The incidence packet of one selected path. Its Taylor arrow is
the entire chosen transfer, with no separately postulated columns. -/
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

variable (m : Ops k S.labels.Label) (s : Ops k Q.I)
    (W : Typed Q (S.endFrame i m) p)

def packet (W : Typed Q (S.endFrame i m) p) : AnchoredArrow k S.labels.Label Q.I S.matrixIncidence i :=
  fromMinimalPath m s W.f (S.selected i Q p)

theorem packet_valid
    (src : ContactDescent.Small.Minimal Q.wt s) (ds : Q.d = insertionBar Q.wt s)
    (corner : ContactDescent.Small.Minimal (S.labels.degree ∘ (Subtype.val : S.Cut i → S.labels.Label))
      (atObject S.matrixIncidence i m)) :
    (S.packet i Q p m s W).Valid S.labels.degree Q.wt := by
  have he : unary W.f = (S.selected i Q p).toLinearMap := W.first
  refine fromMinimalPath_valid m s W.f (S.selected i Q p) he src corner W.zero ?_ W.proj W.inverse
  rw [← ds]
  exact W.chain

theorem packet_strict :
    Strict Q.unit (S.unitCut i) (S.packet i Q p m s W).arrow := W.strict

theorem packet_first :
    unary (S.packet i Q p m s W).arrow = (S.selected i Q p).toLinearMap := W.first

theorem packet_value (j : Q.I) (n : ℤ) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ ((S.packet i Q p m s W).arrow [j]) =
      S.row i i n (Assemble.readPath D.dg (S.labels.obj i) p n x) := by
  rw [← unary_single (S.packet i Q p m s W).arrow j,S.packet_first]
  exact S.selected_whole i Q p j n x src

theorem packet_reverse (j : S.Cut i) :
    (S.packet i Q p m s W).inverse.back j = (S.selected i Q p).symm (Finsupp.single j 1) := rfl

#print axioms packet
#print axioms packet_valid
#print axioms packet_strict
#print axioms packet_first
#print axioms packet_value
#print axioms packet_reverse
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

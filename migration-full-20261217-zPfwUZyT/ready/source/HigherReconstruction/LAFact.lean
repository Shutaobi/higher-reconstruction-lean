import HigherReconstruction.LABridge
import HigherReconstruction.LAChosen

/-! The incidence packet recovered on the selected path. -/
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

variable (m : Ops k S.labels.Label) (s : Ops k Q.I) (G : ∀ V : Live k, Frame V)
  (a : G X = Q) (c : G (S.liveEnd i) = S.endFrame i m)
  (path : Transfers G (X:=X) (Y:=S.liveEnd i) p)

def packetFrom : AnchoredArrow k S.labels.Label Q.I S.matrixIncidence i :=
  S.packet i Q p m s (typed_of_frames path Q (S.endFrame i m) a c)

theorem packetFrom_valid
    (src : ContactDescent.Small.Minimal Q.wt s) (ds : Q.d = insertionBar Q.wt s)
    (corner : ContactDescent.Small.Minimal
      (S.labels.degree ∘ (Subtype.val : S.Cut i → S.labels.Label))
      (atObject S.matrixIncidence i m)) :
    (S.packetFrom i Q p m s G a c path).Valid S.labels.degree Q.wt ∧
      Strict Q.unit (S.unitCut i) (S.packetFrom i Q p m s G a c path).arrow :=
  ⟨S.packet_valid i Q p m s (typed_of_frames path Q (S.endFrame i m) a c) src ds corner,
    S.packet_strict i Q p m s (typed_of_frames path Q (S.endFrame i m) a c)⟩

theorem packetFrom_whole (n : ℤ) (j : Q.I) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩
      ((S.packetFrom i Q p m s G a c path).arrow [j]) =
      S.row i i n (Assemble.readPath D.dg (S.labels.obj i) p n x) :=
  S.packet_value i Q p m s (typed_of_frames path Q (S.endFrame i m) a c) j n x src

#print axioms packetFrom
#print axioms packetFrom_valid
#print axioms packetFrom_whole
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

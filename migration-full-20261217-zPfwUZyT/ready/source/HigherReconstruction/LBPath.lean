import HigherReconstruction.LBPort
import HigherReconstruction.LALiteral

/-! The actual source and shared incidence frame need not be the value
of a single global frame selector at the two terminal visits. -/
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
variable (m : Ops k S.labels.Label) (s : Ops k Q.I) (G : ∀ V : Live k, Frame V)
  (path : Transfers G (X:=X) (Y:=S.liveEnd i) p)
  (a : Port Q (G X)) (c : Port (G (S.liveEnd i)) (S.endFrame i m))

def linked : AnchoredArrow k S.labels.Label Q.I S.matrixIncidence i :=
  S.packet i Q p m s (between path a c)

theorem linked_valid
    (src : ContactDescent.Small.Minimal Q.wt s) (ds : Q.d = insertionBar Q.wt s)
    (corner : ContactDescent.Small.Minimal
      (S.labels.degree ∘ (Subtype.val : S.Cut i → S.labels.Label))
      (atObject S.matrixIncidence i m)) :
    (S.linked i Q p m s G path a c).Valid S.labels.degree Q.wt ∧
      Strict Q.unit (S.unitCut i) (S.linked i Q p m s G path a c).arrow :=
  ⟨S.packet_valid i Q p m s (between path a c) src ds corner,
    S.packet_strict i Q p m s (between path a c)⟩

theorem linked_whole (n : ℤ) (j : Q.I) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩
      ((S.linked i Q p m s G path a c).arrow [j]) =
      S.row i i n (Assemble.readPath D.dg (S.labels.obj i) p n x) :=
  S.packet_value i Q p m s (between path a c) j n x src

theorem linked_independent
    (G' : ∀ V : Live k, Frame V) (path' : Transfers G' (X:=X) (Y:=S.liveEnd i) p)
    (a' : Port Q (G' X)) (c' : Port (G' (S.liveEnd i)) (S.endFrame i m)) (j : Q.I) :
    (S.linked i Q p m s G path a c).arrow [j] =
      (S.linked i Q p m s G' path' a' c').arrow [j] := by
  unfold linked
  rw [← unary_single (S.packet i Q p m s (between path a c)).arrow j,
    ← unary_single (S.packet i Q p m s (between path' a' c')).arrow j,
    S.packet_first,S.packet_first]

#print axioms linked
#print axioms linked_valid
#print axioms linked_whole
#print axioms linked_independent
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

import HigherReconstruction.KZPath

/-! Read a path of marked transfers in the *same* chosen diagonal frame.
A change of target coordinates only gives a unary statement here.
For equality at all arities the frame must really be the selected one. -/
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

def reexpress (L : Frame (S.liveEnd i)) :
    Letters k L.I ≃ₗ[k] Letters k (S.Cut i) :=
  L.mark.trans (S.endMark i).symm

theorem reexpress_actual (m : Ops k S.labels.Label) (x : Letters k (S.Cut i)) :
    S.reexpress i (S.endFrame i m) x = x :=
  (S.endMark i).symm_apply_apply _

variable (F : ∀ X : Live k, Frame X)
  (h : Transfers F (X:=X) (Y:=S.liveEnd i) p)

theorem trace_first (j : (F X).I) :
    S.reexpress i (F (S.liveEnd i)) ((traverse F h).f [j]) =
      S.selected i (F X) p (Finsupp.single j 1) := by
  rw [← unary_single (traverse F h).f j,(traverse F h).unary_eq]
  let e := DFinsupp.mapRange.linearEquiv (fun n => p.equiv n)
  exact congrArg (S.endMark i).symm
    ((F (S.liveEnd i)).mark.apply_symm_apply (e ((F X).mark (Finsupp.single j 1))))

theorem trace_whole (j : (F X).I) (n : ℤ) (x : COS.H X.val n)
    (src : (F X).mark (Finsupp.single j 1) = DFinsupp.single n x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩
      (S.reexpress i (F (S.liveEnd i)) ((traverse F h).f [j])) =
      S.row i i n (Assemble.readPath D.dg (S.labels.obj i) p n x) := by
  rw [S.trace_first i p F h j,S.selected_whole i (F X) p j n x src]

theorem trace_column (j : (F X).I) (n : ℤ) (x : COS.H X.val n)
    (src : (F X).mark (Finsupp.single j 1) = DFinsupp.single n x)
    (y : Letters k (S.Cut i)) (ht : ∀ a ∈ y.support, S.labels.degree a.val = n-1) :
    y = S.reexpress i (F (S.liveEnd i)) ((traverse F h).f [j]) ↔
      S.readEnd i y n = Assemble.readPath D.dg (S.labels.obj i) p n x := by
  rw [S.trace_first i p F h j]
  exact S.column_iff i (F X) p j n x src y ht

#print axioms reexpress
#print axioms reexpress_actual
#print axioms trace_first
#print axioms trace_whole
#print axioms trace_column
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

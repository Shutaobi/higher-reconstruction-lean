import HigherReconstruction.LBPath

/-! The repeated-vertex-safe full path application. Homogeneity of each
source column is the sole reading condition below; it is discharged for
the actual sec/proj packet. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
universe v
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200

open ContactDescent.Small.SelectedCells HHBarMap HHPrimitive.Anchor.Local
variable {k : Type} [Field k] {J : ℤ → Type}
   {C : Category.{0,0,v} k} {E T : C.Obj} (S : ShiftRows C E T) (i : ShiftRows.Slot.{0})
   (Z : COS.AlgebraDG k) (live : Nontrivial (COS.H Z 0))
   (p : COS.Zigzag Z (S.liveEnd i).val) (M : Ops k S.labels.Label)
   (u : J 0) (m : Ops k (Sigma J))
   (r : Letters k (Sigma J) ≃ₗ[k] (Π₀ n, COS.H Z n))

local notation "X₀" => (Subtype.mk Z live : Live k)
local notation "Q" => markedFrame (Y:=Z) live u m r

def SelectedColumns : Prop :=
  ∀ (n : ℤ) (j : J n), r (Finsupp.single (⟨n,j⟩ : Sigma J) 1) =
    DFinsupp.single n (r (Finsupp.single (⟨n,j⟩ : Sigma J) 1) n)

def Linked : Prop :=
  ∀ (G : ∀ X : Live k, Frame X) (path : Transfers G (X:=X₀) (Y:=S.liveEnd i) p)
    (a : Port Q (G X₀)) (c : Port (G (S.liveEnd i)) (S.endFrame i M)),
    ContactDescent.Small.Minimal (susp J) m →
    ContactDescent.Small.Minimal
      (S.labels.degree ∘ (Subtype.val : S.Cut i → S.labels.Label))
      (atObject S.matrixIncidence i M) →
    let B := S.linked i (X:=X₀) Q p M m G path a c
    B.Valid S.labels.degree (susp J) ∧
      Strict (⟨0,u⟩ : Sigma J) (S.unitCut i) B.arrow ∧
      (∀ (n : ℤ) (j : J n),
        Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ (B.arrow [⟨n,j⟩]) =
          S.row i i n (Assemble.readPath C.dg (S.labels.obj i) p n
            (r (Finsupp.single (⟨n,j⟩ : Sigma J) 1) n)))

theorem linked_table (h : SelectedColumns Z r) : Linked S i Z live p M u m r := by
  intro G path a c hm corner
  have q := S.linked_valid i (X:=X₀) Q p M m G path a c hm rfl corner
  exact ⟨q.1,q.2,fun n j =>
    S.linked_whole i (X:=X₀) Q p M m G path a c n ⟨n,j⟩ _ (h n j)⟩

def UseLinked : Prop := Linked S i Z (live_of_path S i Z p) p M u m r

theorem use_linked (h : SelectedColumns Z r) : UseLinked S i Z p M u m r :=
  linked_table S i Z (live_of_path S i Z p) p M u m r h

#print axioms SelectedColumns
#print axioms Linked
#print axioms linked_table
#print axioms UseLinked
#print axioms use_linked
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end

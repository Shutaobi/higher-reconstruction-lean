import HigherReconstruction.LAFact

/-! First fix the common marked end. This keeps the application universe
and all comparison data while delaying the very large concrete expression
for the assembled full Koszul dg algebra. -/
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

open ContactDescent.Small.SelectedCells HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}
   {C : Category.{0,0,v} k} {E T : C.Obj} (S : ShiftRows C E T) (i : ShiftRows.Slot.{0})
   (Z : COS.AlgebraDG k) (live : Nontrivial (COS.H Z 0))
   (p : COS.Zigzag Z (S.liveEnd i).val) (M : Ops k S.labels.Label)
   (u : J 0) (m : Ops k (Sigma J))
   (r : Letters k (Sigma J) ≃ₗ[k] (Π₀ n, COS.H Z n))

local notation "X₀" => (Subtype.mk Z live : Live k)
local notation "Q" => markedFrame (Y:=Z) live u m r

include p in
theorem live_of_path : Nontrivial (COS.H Z 0) :=
  Assemble.read_live (X:=Z) (L:=C.dg) (y:=S.labels.obj i) p (S.alive i.1 i.2.down)

def Apply : Prop :=
  ∀ (G : ∀ X : Live k, Frame X) (a : G X₀ = Q) (c : G (S.liveEnd i) = S.endFrame i M)
    (path : Transfers G (X:=X₀) (Y:=S.liveEnd i) p),
    ContactDescent.Small.Minimal (susp J) m →
    ContactDescent.Small.Minimal
      (S.labels.degree ∘ (Subtype.val : S.Cut i → S.labels.Label))
      (atObject S.matrixIncidence i M) →
    let B := S.packetFrom i (X:=X₀) Q p M m G a c path
    B.Valid S.labels.degree (susp J) ∧
      Strict (⟨0,u⟩ : Sigma J) (S.unitCut i) B.arrow ∧
      (∀ (n : ℤ) (j : J n) (x : COS.H Z n),
        r (Finsupp.single (⟨n,j⟩ : Sigma J) 1) = DFinsupp.single n x →
        Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ (B.arrow [⟨n,j⟩]) =
          S.row i i n (Assemble.readPath C.dg (S.labels.obj i) p n x))

theorem apply_table : Apply S i Z live p M u m r := by
  intro G a c path hm corner
  have h := S.packetFrom_valid i (X:=X₀) Q p M m G a c path hm rfl corner
  exact ⟨h.1,h.2,fun n j x hx =>
    S.packetFrom_whole i (X:=X₀) Q p M m G a c path n ⟨n,j⟩ x hx⟩

def UsePath : Prop := Apply S i Z (live_of_path S i Z p) p M u m r

theorem use_path : UsePath S i Z p M u m r :=
  apply_table S i Z (live_of_path S i Z p) p M u m r

#print axioms live_of_path
#print axioms UsePath
#print axioms use_path
#print axioms Apply
#print axioms apply_table
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end

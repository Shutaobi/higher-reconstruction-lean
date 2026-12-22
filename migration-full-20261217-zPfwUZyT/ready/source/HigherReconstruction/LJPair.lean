import HigherReconstruction.LJMark
import HigherReconstruction.LHFinal

/-! Both selected comparisons come from a single transfer on the
actual native shifted dg collection. No independent end-corner
projection, agreement, section or homotopy is an input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open HigherReconstruction.Periodic (cls unitCy)
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 145000
variable {k : Type} [Field k] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → P k I} {b' : I' → P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)

variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')
  (M : Ops k h.rows.some.labels.Label)

open HHPrimitive.Anchor.Local

variable (D : LHInput k) (F : ShiftRows.Native.Projection h.rows.some M)
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

def commonLeft := h.leftSigned A M
  (SplitRecord.obtained (b:=b) h.live.1 D h.path₀ (F.down h.rows.some.labels.originE obj))

def commonRight := h.rightSigned B M
  (SplitRecord.obtained (b:=b') h.live.2 D h.path₁ (F.down h.rows.some.labels.originT obj))

theorem selected_common
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells
      (h.commonLeft A M D F obj) ((h.commonRight B M D F obj).insertCells cells) :=
  h.selected_local A B M D (F.down h.rows.some.labels.originE obj)
    (F.down h.rows.some.labels.originT obj) L cells obj layout typed thick

#print axioms commonLeft
#print axioms commonRight
#print axioms selected_common
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

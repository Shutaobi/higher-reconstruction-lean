import HigherReconstruction.LKObject
import HigherReconstruction.LJPair

/-! The same selected table gives the two marks, products, and all
shifts of the actual two regular anchors. -/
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
    (hm : ShiftRows.Native.Shape h.rows.some M)
variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

theorem selected_product
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells
      (h.commonLeft A M D F (F.objectwise hm))
      ((h.commonRight B M D F (F.objectwise hm)).insertCells cells) ∧
    h.rows.some.Binary M ∧
    Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M ∧
    ∀ i : ShiftRows.Slot.{0},
      (h.rows.some.shiftRow i).Valid h.rows.some.matrixIncidence h.rows.some.labels.degree
        (ShiftRows.orig i) i i.2.down
        (ShiftRows.negBit (i.2.down-1)) (ShiftRows.negBit (-i.2.down-1)) M :=
  ⟨h.selected_common A B M D F (F.objectwise hm) L cells layout typed thick,
   F.binary hm.minimal,F.objectwise hm,F.shift hm.minimal⟩

#print axioms selected_product
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

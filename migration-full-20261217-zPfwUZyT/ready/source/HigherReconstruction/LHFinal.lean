import HigherReconstruction.LHApply
import HigherReconstruction.LGPair

/-! One local strictly-unital LH result at live dg algebras.
Nothing else is supplied along either path. The reversed target maps
are still the entries of the chosen common table, not independent models. -/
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

variable (D : LHInput k)
    {P₀ : HHPrimitive.Anchor.Local.Coordinates (h.rows.some.liveEnd h.rows.some.labels.originE)}
    {P₁ : HHPrimitive.Anchor.Local.Coordinates (h.rows.some.liveEnd h.rows.some.labels.originT)}
    (U : PlusDown P₀ (h.rows.some.endFrame h.rows.some.labels.originE M))
    (V : PlusDown P₁ (h.rows.some.endFrame h.rows.some.labels.originT M))
variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

theorem selected_local
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells
      (h.leftSigned A M (SplitRecord.obtained (b:=b) h.live.1 D h.path₀ U))
      ((h.rightSigned B M (SplitRecord.obtained (b:=b') h.live.2 D h.path₁ V)).insertCells cells) :=
  h.selected_signed A B M _ _ L cells obj layout typed thick

#print axioms selected_local
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

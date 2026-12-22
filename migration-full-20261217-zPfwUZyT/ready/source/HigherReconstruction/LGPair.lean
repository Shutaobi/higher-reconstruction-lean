import HigherReconstruction.LGAnchor

/-! The original paired endpoint with the literal Koszul Taylor rows,
the corresponding +d marked reverse transfers on both corners, and
the very same lifted finite witness. -/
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

variable (a : SplitRecord.Cross (b:=b) h.live.1 (h.rows.some.endFrame h.rows.some.labels.originE M) h.path₀)
  (c : SplitRecord.Cross (b:=b') h.live.2 (h.rows.some.endFrame h.rows.some.labels.originT M) h.path₁)

variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

theorem selected_signed
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells
      (h.leftSigned A M a) ((h.rightSigned B M c).insertCells cells) := by
  have x := h.rows.some.packet_valid h.rows.some.labels.originE (X:=h.source₀)
    (A.frame h.live.1) h.path₀ M A.m (A.comparison h.live.1 a) A.minimal rfl
    (obj.two_corners h.rows.some.labels.originE h.rows.some.labels.originT).1
  have y := h.rows.some.packet_valid h.rows.some.labels.originT (X:=h.source₁)
    (B.frame h.live.2) h.path₁ M B.m (B.comparison h.live.2 c) B.minimal rfl
    (obj.two_corners h.rows.some.labels.originE h.rows.some.labels.originT).2
  exact ⟨x,(h.rightSigned B M c).insert_valid cells L ShiftRows.orig layout typed thick y,
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,A.full,B.full,(A.comparison h.live.1 a).strict,
    (B.comparison h.live.2 c).strict,h.signed_left_mark A M a,h.signed_right_mark B M c⟩

#print axioms selected_signed
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

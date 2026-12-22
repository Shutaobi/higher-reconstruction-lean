import HigherReconstruction.LDWalk
import HigherReconstruction.LCOriginal

/-! Actual original split probes with the raw dg presentations and
literal strict edges on each of the two selected traversals. -/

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
variable (m : Ops k S.labels.Label) (s : Ops k Q.I)


def actualCourse (v : Ends Q (S.endFrame i m) p) : S.Course i Q p m :=
  ⟨v.family,v.steps.steps,localPort v.start v.enter,localPort v.leave v.stop⟩

#print axioms actualCourse
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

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
variable (u : Ends (X:=h.source₀) (A.frame h.live.1)
    (h.rows.some.endFrame h.rows.some.labels.originE M) h.path₀)
  (v : Ends (X:=h.source₁) (B.frame h.live.2)
    (h.rows.some.endFrame h.rows.some.labels.originT M) h.path₁)

variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

def beginLeft := h.rows.some.actualCourse h.rows.some.labels.originE (X:=h.source₀)
  (A.frame h.live.1) h.path₀ M u
def beginRight := h.rows.some.actualCourse h.rows.some.labels.originT (X:=h.source₁)
  (B.frame h.live.2) h.path₁ M v

theorem selected_lh
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells
      (h.leftActual A M (h.beginLeft A M u)) (h.generatorActual B M (h.beginRight B M v) cells) :=
  h.selected_pair A B M (h.beginLeft A M u) (h.beginRight B M v) L cells obj layout typed thick

#print axioms beginLeft
#print axioms beginRight
#print axioms selected_lh
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

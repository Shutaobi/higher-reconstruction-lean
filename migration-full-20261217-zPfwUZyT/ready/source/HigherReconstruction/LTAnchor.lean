import HigherReconstruction.LKFinal
import HigherReconstruction.LSPush
/-! At the actual original clean split points, the two dg legs and
both generation equations are read through a single common mixed
projection. Cells are computed from the two raw dg retractions,
not supplied as a certificate over the already-minimalized category. -/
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
variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N)

variable (p : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originT 0 2)
    (q : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originE 1 3)

def rawCells := (p.push F hm.minimal).cells (q.push F hm.minimal)

theorem selected_raw
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT) :
    h.Original A B M L (h.rawCells M F hm L p q) (h.commonLeft A M D F (F.objectwise hm)) ((h.commonRight B M D F (F.objectwise hm)).insertCells (h.rawCells M F hm L p q)) ∧
    h.rows.some.GenuinePair ((h.commonRight B M D F (F.objectwise hm)).insertCells (h.rawCells M F hm L p q)) L h.rows.some.labels.originE ∧
    h.rows.some.Binary M ∧
    Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M ∧
    ∀ i : ShiftRows.Slot.{0},
      (h.rows.some.shiftRow i).Valid h.rows.some.matrixIncidence h.rows.some.labels.degree
        (ShiftRows.orig i) i i.2.down
        (ShiftRows.negBit (i.2.down-1)) (ShiftRows.negBit (-i.2.down-1)) M := by
  have w := h.selected_product A B M D F hm L (h.rawCells M F hm L p q) layout
    ((p.push F hm.minimal).diagram (q.push F hm.minimal))
    ((p.push F hm.minimal).valid (q.push F hm.minimal) hm.minimal)
  have z : ContactDescent.Small.Minimal h.rows.some.labels.degree ((h.commonRight B M D F (F.objectwise hm)).insertCells (h.rawCells M F hm L p q)).base := by
    rw [w.1.shared.2.1]
    exact hm.minimal
  refine ⟨w.1,(h.rows.some.pair_iff ((h.commonRight B M D F (F.objectwise hm)).insertCells (h.rawCells M F hm L p q)) w.1.onT z).mpr ?_,w.2⟩
  rw [w.1.shared.2.2]
  exact (p.push F hm.minimal).units (q.push F hm.minimal)

#print axioms rawCells
#print axioms selected_raw
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

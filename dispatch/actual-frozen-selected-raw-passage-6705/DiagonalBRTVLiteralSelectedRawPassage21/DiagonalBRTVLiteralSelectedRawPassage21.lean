import HigherReconstruction.DiagonalSelectedTwTransit
import HigherReconstruction.LTAnchor

/-! Pass the already supplied pair of actual original RawTw witnesses
through the frozen one-field construction. Unlike selected_through,
this entry does not choose a different raw pair from the Hull classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
variable {k K : Type} [Field k] [Field K] {I I' : Type}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {S : Singularity k R₀} {S' : Singularity k R₁}
  {r : Route S'.supported S.supported} {T : S.supported.Obj}
variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)] {N : ℕ}

theorem passage_of_selectedRawTw21
    {a : I → P k I} {a' : I' → P k I'}
    (h : AtRegular (S:=S) (S':=S') r a a' T)
    (A : SplitRecord a J) (B : SplitRecord a' J')
    (D : LHInput k) (M : Ops k h.rows.some.labels.Label)
    (F : ShiftRows.Native.Projection h.rows.some M) (hm : ShiftRows.Native.Shape h.rows.some M)
    (L : Layout ShiftRows.Slot.{0} N)
    (p : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originT 0 2)
    (q : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originE 1 3)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (align : ∀ x : ShiftRows.Slot.{0}, L.shift x = x.2.down)
    (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K) :
    Nonempty (h.Passage A B L
      (h.commonLeft A M D F (F.objectwise hm))
      ((h.commonRight B M D F (F.objectwise hm)).insertCells (h.rawCells M F hm L p q))
      K pre) := by
  obtain ⟨init,pair,bin,whole,_⟩ := h.selected_raw A B M D F hm L p q layout
  exact h.passage A B M L (h.rawCells M F hm L p q) _ _
    pre cpre emb init pair align bin whole

#print axioms passage_of_selectedRawTw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

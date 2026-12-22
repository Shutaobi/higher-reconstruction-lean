import HigherReconstruction.DiagonalSelectedTwTransit
import HigherReconstruction.MFMiddle

/-! Package the supplied two raw twists rather than choosing them again
from the generator hulls. The initial witnesses and the common-field
passage both refer to the explicit original arrows and these same cells. -/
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
  {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)] {N : ℕ}

theorem taken_of_selected_explicit_raw21
    {a : I → P k I} {a' : I' → P k I'}
    (h : AtRegular (S:=S) (S':=S') r a a' T)
    (A : SplitRecord a J) (B : SplitRecord a' J') (D : NativeMiddle.Family k)
    (M : Ops k h.rows.some.labels.Label)
    (F : ShiftRows.Native.Projection h.rows.some M) (hm : ShiftRows.Native.Shape h.rows.some M)
    (L : Layout ShiftRows.Slot.{0} N)
    (x : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originT 0 2)
    (y : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originE 1 3)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (align : ∀ z : ShiftRows.Slot.{0}, L.shift z = z.2.down)
    (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K) :
    ∃ d : h.Taken A B pre K,
      d.N = N ∧ HEq d.L L ∧ d.original = M ∧
      HEq d.cells (h.rawCells M F hm L x y) ∧
      d.p.P.change d.p.base.subtype = h.explicitLeft A M D F hm ∧
      HEq (d.p.Q.change d.p.base.subtype)
        ((h.explicitRight B M D F hm).insertCells (h.rawCells M F hm L x y)) := by
  obtain ⟨init,pair,bin,whole,_⟩ := h.selected_explicit A B M D F hm L x y layout
  obtain ⟨p⟩ := h.passage A B M L (h.rawCells M F hm L x y) _ _
    pre cpre emb init pair align bin whole
  let d : h.Taken A B pre K := ⟨N,L,M,h.rawCells M F hm L x y,_,_,init,p⟩
  exact ⟨d,rfl,HEq.rfl,rfl,HEq.rfl,p.p_old,heq_of_eq p.q_old⟩

#print axioms taken_of_selected_explicit_raw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

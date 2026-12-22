import HigherReconstruction.LCValid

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

variable (v₀ : h.rows.some.Course h.rows.some.labels.originE (X:=h.source₀) (A.frame h.live.1) h.path₀ M)
  (v₁ : h.rows.some.Course h.rows.some.labels.originT (X:=h.source₁) (B.frame h.live.2) h.path₁ M)

variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N) (cells : TwoGeneration k h.rows.some.labels.Label N)

/-- Statement at the original regular objects, not a request for an
arrow at some abstract equivalent pair. Both labels and every homogeneous
column are fixed by the given dg paths and section representatives. -/
structure Original
    (P : AnchoredArrow k h.rows.some.labels.Label (Sigma J)
      h.rows.some.matrixIncidence h.rows.some.labels.originE)
    (Q : ChosenGenerator k h.rows.some.labels.Label (Sigma J') N
      h.rows.some.matrixIncidence h.rows.some.labels.originT) : Prop where
  onE : P.Valid h.rows.some.labels.degree (susp J)
  onT : Q.Valid L ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.degree (susp J')
  shared : P.base = M ∧ Q.base = M ∧ Q.cells = cells
  sources : P.source = A.m ∧ Q.source = B.m
  split₀ : A.original.FullValid P.source ∧ UnitRows (⟨0,A.u⟩ : Sigma J) A.original.out
  split₁ : B.original.FullValid Q.source ∧ UnitRows (⟨0,B.u⟩ : Sigma J') B.original.out
  unit₀ : Strict (⟨0,A.u⟩ : Sigma J) (h.rows.some.unitCut h.rows.some.labels.originE) P.arrow
  unit₁ : Strict (⟨0,B.u⟩ : Sigma J') (h.rows.some.unitCut h.rows.some.labels.originT) Q.arrow
  atE : ∀ n (j : J n), P.arrow [⟨n,j⟩] = h.rows.some.atSlot h.rows.some.labels.originE
    h.rows.some.labels.atE n (h.pi₀ n (A.value n j))
  atT : ∀ n (j : J' n), Q.arrow [⟨n,j⟩] = h.rows.some.atSlot h.rows.some.labels.originT
    h.rows.some.labels.atT n (h.pi₁ n (B.value n j))

theorem selected_pair
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    h.Original A B M L cells (h.leftActual A M v₀) (h.generatorActual B M v₁ cells) := by
  have a := h.actual_left_valid A M v₀ obj
  have b := h.actual_right_valid B M v₁ L cells obj layout typed thick
  exact ⟨a.1,b.1,h.common_target A B M v₀ v₁ cells,⟨rfl,rfl⟩,A.full,B.full,
    a.2,b.2,h.left_mark A M v₀,h.right_mark B M v₁⟩

#print axioms Original
#print axioms selected_pair
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

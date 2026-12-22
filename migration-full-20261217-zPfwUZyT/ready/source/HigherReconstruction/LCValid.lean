import HigherReconstruction.LCMarks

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

/-- The two-cell diagram is added only to the right anchor. -/
def generatorActual : ChosenGenerator k h.rows.some.labels.Label (Sigma J') N
    h.rows.some.matrixIncidence h.rows.some.labels.originT :=
  (h.rightActual B M v₁).insertCells cells

theorem common_target :
    (h.leftActual A M v₀).base = M ∧
    (h.generatorActual B M v₁ cells).base = M ∧
    (h.generatorActual B M v₁ cells).cells = cells :=
  ⟨rfl,rfl,rfl⟩

theorem actual_left_valid
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M) :
    (h.leftActual A M v₀).Valid h.rows.some.labels.degree (susp J) ∧
    Strict (⟨0,A.u⟩ : Sigma J) (h.rows.some.unitCut h.rows.some.labels.originE)
      (h.leftActual A M v₀).arrow :=
  h.rows.some.adm_valid h.rows.some.labels.originE (X:=h.source₀) (A.frame h.live.1) h.path₀ M A.m v₀
    obj A.minimal rfl

theorem actual_right_valid
    (obj : Objectwise h.rows.some.matrixIncidence h.rows.some.labels.degree h.rows.some.unitLabel M)
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT)
    (typed : L.Diagram h.rows.some.matrixIncidence cells)
    (thick : cells.Valid M h.rows.some.labels.degree (fun _ => 0)) :
    (h.generatorActual B M v₁ cells).Valid L ShiftRows.orig h.rows.some.labels.originE
      h.rows.some.labels.degree (susp J') ∧
    Strict (⟨0,B.u⟩ : Sigma J') (h.rows.some.unitCut h.rows.some.labels.originT)
      (h.generatorActual B M v₁ cells).arrow := by
  have v := h.rows.some.adm_valid h.rows.some.labels.originT (X:=h.source₁) (B.frame h.live.2) h.path₁
    M B.m v₁ obj B.minimal rfl
  exact ⟨(h.rightActual B M v₁).insert_valid cells L ShiftRows.orig layout typed thick v.1,v.2⟩

#print axioms generatorActual
#print axioms common_target
#print axioms actual_left_valid
#print axioms actual_right_valid
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

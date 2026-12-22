import HigherReconstruction.LGRoute

/-! Two actual anchors with their original, unsigned, unit and
homogeneous columns. -/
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

def leftSigned : AnchoredArrow k h.rows.some.labels.Label (Sigma J) h.rows.some.matrixIncidence h.rows.some.labels.originE :=
  h.rows.some.packet h.rows.some.labels.originE (X:=h.source₀) (A.frame h.live.1) h.path₀ M A.m
    (A.comparison h.live.1 a)

def rightSigned : AnchoredArrow k h.rows.some.labels.Label (Sigma J') h.rows.some.matrixIncidence h.rows.some.labels.originT :=
  h.rows.some.packet h.rows.some.labels.originT (X:=h.source₁) (B.frame h.live.2) h.path₁ M B.m
    (B.comparison h.live.2 c)

theorem signed_left_mark (n : ℤ) (j : J n) :
    (h.leftSigned A M a).arrow [⟨n,j⟩] =
      h.rows.some.atSlot h.rows.some.labels.originE h.rows.some.labels.atE n (h.pi₀ n (A.value n j)) := by
  rw [← unary_single (h.leftSigned A M a).arrow ⟨n,j⟩,leftSigned,h.rows.some.packet_first]
  exact h.left_column (A.frame h.live.1) ⟨n,j⟩ n _ (A.read h.live.1 n j)

theorem signed_right_mark (n : ℤ) (j : J' n) :
    (h.rightSigned B M c).arrow [⟨n,j⟩] =
      h.rows.some.atSlot h.rows.some.labels.originT h.rows.some.labels.atT n (h.pi₁ n (B.value n j)) := by
  rw [← unary_single (h.rightSigned B M c).arrow ⟨n,j⟩,rightSigned,h.rows.some.packet_first]
  exact h.right_column (B.frame h.live.2) ⟨n,j⟩ n _ (B.read h.live.2 n j)

#print axioms leftSigned
#print axioms rightSigned
#print axioms signed_left_mark
#print axioms signed_right_mark
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

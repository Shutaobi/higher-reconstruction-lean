import HigherReconstruction.KZSlo

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular
open HigherReconstruction.Periodic (cls unitCy)
universe u
set_option maxRecDepth 5300
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 145000
variable {k : Type u} [Field k] {I I' : Type u}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → P k I} {b' : I' → P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)

local notation "X₀" => Assemble.dg (HExt.model b false)
local notation "X₁" => Assemble.dg (HExt.model b' false)


def source₀ : Live k := ⟨X₀,h.live.1⟩
def source₁ : Live k := ⟨X₁,h.live.2⟩

local notation "u₁" => h.rows.some.labels.originE
local notation "v₁" => h.rows.some.labels.originT

def path₀ : COS.Zigzag h.source₀.val (h.rows.some.liveEnd u₁).val :=
  h.rows.some.slotPath u₁ (X:=h.source₀) h.rows.some.labels.atE h.left.some
def path₁ : COS.Zigzag h.source₁.val (h.rows.some.liveEnd v₁).val :=
  h.rows.some.slotPath v₁ (X:=h.source₁) h.rows.some.labels.atT h.right.some

theorem left_column (Q : Frame h.source₀) (j : Q.I) (n : ℤ) (x : COS.H h.source₀.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    h.rows.some.selected u₁ Q h.path₀ (Finsupp.single j 1) =
      h.rows.some.atSlot u₁ h.rows.some.labels.atE n (h.pi₀ n x) :=
  h.rows.some.original u₁ h.rows.some.labels.atE Q h.left.some j n x src

theorem right_column (Q : Frame h.source₁) (j : Q.I) (n : ℤ) (x : COS.H h.source₁.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    h.rows.some.selected v₁ Q h.path₁ (Finsupp.single j 1) =
      h.rows.some.atSlot v₁ h.rows.some.labels.atT n (h.pi₁ n x) :=
  h.rows.some.original v₁ h.rows.some.labels.atT Q h.right.some j n x src

#print axioms source₀
#print axioms source₁
#print axioms path₀
#print axioms path₁
#print axioms left_column
#print axioms right_column
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

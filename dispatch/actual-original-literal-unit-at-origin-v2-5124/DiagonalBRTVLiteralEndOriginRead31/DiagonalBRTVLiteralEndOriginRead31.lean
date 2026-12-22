import HigherReconstruction.DiagonalBRTVMatrixDiagonalOriginTest31

/-! The diagonal entry read of the original literal degree-zero
cochain; exact on its own identity and on the actual signed incoming
boundary. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I} (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev originReadLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => originReadLiteralTable31 F
local notation "φ" => algebraMap k (P k I)

def literalEndDiagonalOriginRead31 (i : Q.down.size.idx) (x : ((ℒ).hom Q Q).X 0) : k :=
  constantCoeff (Z2.raw φ x i i)

theorem literalEndDiagonalOriginRead_id31 (i : Q.down.size.idx) :
    literalEndDiagonalOriginRead31 Q i ((ℒ).id Q) = 1 := by
  classical
  rw [literalEndDiagonalOriginRead31,Z2.entry_id]
  simp [Matrix.one_apply]

theorem literalEndDiagonalOriginRead_boundary31 (i : Q.down.size.idx)
    (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0) (w : ((ℒ).hom Q Q).X (-1)) :
    literalEndDiagonalOriginRead31 Q i (((ℒ).hom Q Q).d (-1) w) = 0 := by
  let W : Matrix Q.down.size.idx Q.down.size.idx (P k I) := Z2.raw φ w
  have he : Z2.raw φ (((ℒ).hom Q Q).d (-1) w) = Q.down.D * W + W * Q.down.D := by
    simpa only [W,DiagonalWeights.twist, if_neg (show (-1:ℤ) % 2 ≠ 0 by decide),
      sub_neg_eq_add] using Z2.entry_d φ (q:=Q) (r':=Q) (n:=(-1:ℤ)) w
  unfold literalEndDiagonalOriginRead31
  rw [he]
  exact matrixDiagonal_addBoundary_readZero31 (constantCoeff : P k I →+* k) Q.down.D W hD i

#print axioms literalEndDiagonalOriginRead_id31
#print axioms literalEndDiagonalOriginRead_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

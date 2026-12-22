import HigherReconstruction.DiagonalBRTVLiteralEndOriginRead31

/-! Pass the genuine closed-point diagonal read to the exact
boundary submodule. Quotient nonvanishing is a separate elementary
statement over a fixed ambient module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k : Type u} [Field k]

theorem quotient_ne_zero_of_readOne31
    {M : Type v} [AddCommGroup M] [Module k M] (B : Submodule k M)
    (z : M) (read : M → k) (hB : ∀ x ∈ B, read x = 0) (hz : read z = 1) :
    B.mkQ z ≠ 0 := by
  intro h
  have hmem : z ∈ B := (Submodule.Quotient.mk_eq_zero B).mp h
  exact zero_ne_one ((hB z hmem).symm.trans hz)

variable {I : Type u} {F : P k I} (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev literalOriginExactsTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalOriginExactsTable31 F
private abbrev literalOriginExactsCochain31 := (literalOriginExactsTable31 F).hom Q Q

theorem literalEndDiagonalOriginRead_exact31 (i : Q.down.size.idx)
    (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0)
    (z : cycles (literalOriginExactsCochain31 Q) 0) (hz : z ∈ exacts (literalOriginExactsCochain31 Q) 0) :
    literalEndDiagonalOriginRead31 Q i z.val = 0 := by
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=literalOriginExactsCochain31 Q) (n:=(-1:ℤ)) z.val).mp hz
  exact (congrArg (literalEndDiagonalOriginRead31 Q i) hw).symm.trans
    (literalEndDiagonalOriginRead_boundary31 Q i hD w)

#print axioms quotient_ne_zero_of_readOne31
#print axioms literalEndDiagonalOriginRead_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

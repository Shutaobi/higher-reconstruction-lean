import HigherReconstruction.DiagonalBRTVLiteralEndOriginRead31

/-! Kernel check of the nonzero literal unit, using the original
closed identity and the independently verified literal boundary
read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cycles cls exacts)
universe u
variable {k I : Type u} [Field k] {F : P k I} (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev literalAtOriginTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalAtOriginTable31 F

theorem literalEndIdentity_ne_zero_of_minimal_entries31
    (i : Q.down.size.idx) (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0) :
    (ℒ).ident Q ≠ 0 := by
  intro hi
  let D := (ℒ).hom Q Q
  let z : cycles D 0 := ⟨(ℒ).id Q,(ℒ).closed Q⟩
  have hei : cls D 0 z = 0 := hi
  have hz : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero _).mp hei
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) z.val).mp hz
  have hwd : literalEndDiagonalOriginRead31 Q i (D.d (-1) w) =
      literalEndDiagonalOriginRead31 Q i ((ℒ).id Q) :=
    congrArg (literalEndDiagonalOriginRead31 Q i) hw
  have hwz : literalEndDiagonalOriginRead31 Q i (D.d (-1) w) = 0 :=
    literalEndDiagonalOriginRead_boundary31 Q i hD w
  exact zero_ne_one (hwz.symm.trans (hwd.trans (literalEndDiagonalOriginRead_id31 Q i)))

#print axioms literalEndIdentity_ne_zero_of_minimal_entries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

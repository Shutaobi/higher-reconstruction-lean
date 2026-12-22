import HigherReconstruction.DiagonalBRTVLiteralEndOriginRead31

/-! Exact diagonal detector on the actual boundary submodule. Carry
the arithmetic equality n+1=m through the indexed family explicitly;
for the literal matrix table this transport leaves the original
entry matrix unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cycles exacts)
universe u v
variable {k : Type u} [Field k]

theorem quotient_ne_zero_of_readOne31
    {M : Type v} [AddCommGroup M] [Module k M] (B : Submodule k M)
    (z : M) (read : M → k) (hB : ∀ x ∈ B, read x = 0) (hz : read z = 1) :
    B.mkQ z ≠ 0 := by
  intro h
  have hmem : z ∈ B := (Submodule.Quotient.mk_eq_zero B).mp h
  exact zero_ne_one ((hB z hmem).symm.trans hz)

theorem cochainExact_readZeroAt31 {D : DiagonalTower.Cochain.{u,v} k} {n m : ℤ}
    (e : n+1=m) (read : D.X m → k)
    (h : ∀ w : D.X n, read (cast (congrArg D.X e) (D.d n w)) = 0)
    (z : cycles D m) (hz : z ∈ exacts D m) : read z.val = 0 := by
  subst m
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=n) z.val).mp hz
  exact (congrArg read hw).symm.trans (h w)

variable {I : Type u} {F : P k I} (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev literalOriginExactsTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
private abbrev literalOriginExactsCochain31 := (literalOriginExactsTable31 F).hom Q Q
local notation "φ" => algebraMap k (P k I)

private theorem literalOriginRaw_cast31 {p q : ℤ} (e : p=q)
    (x : (literalOriginExactsCochain31 Q).X p) :
    Z2.raw φ (q:=Q) (r:=Q) (cast (congrArg (literalOriginExactsCochain31 Q).X e) x) =
      Z2.raw φ (q:=Q) (r:=Q) x := by
  cases e
  rfl

theorem literalEndDiagonalOriginRead_exact31 (i : Q.down.size.idx)
    (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0)
    (z : cycles (literalOriginExactsCochain31 Q) 0) (hz : z ∈ exacts (literalOriginExactsCochain31 Q) 0) :
    literalEndDiagonalOriginRead31 Q i z.val = 0 := by
  let C := literalOriginExactsCochain31 Q
  have e : (-1:ℤ)+1=0 := by decide
  refine cochainExact_readZeroAt31 (D:=C) e (literalEndDiagonalOriginRead31 Q i) ?_ z hz
  intro w
  change constantCoeff (Z2.raw φ (q:=Q) (r:=Q)
    (cast (congrArg C.X e) (C.d (-1) w)) i i) = 0
  rw [literalOriginRaw_cast31 Q e (C.d (-1) w)]
  exact literalEndDiagonalOriginRead_boundary31 Q i hD w

#print axioms quotient_ne_zero_of_readOne31
#print axioms cochainExact_readZeroAt31
#print axioms literalEndDiagonalOriginRead_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

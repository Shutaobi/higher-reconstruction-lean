import HigherReconstruction.DiagonalBRTVLiteralCokerProjectionReflect31

/-! Transport the zero of the actual canonical Σ to the quotient
of the exact finite free cover of the same original literal object.
Use the now separated raw quotient injection and projection at 0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita FormalDiagonalHessian
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000
private abbrev coverProjZeroTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => coverProjZeroTable31 k F
local notation "V" => actualSYReferenceSingularity31 k (R:=R)

theorem actualLiteralCoker_coverZero_of_originalProjection31 {Q : Z2.Label F}
    (a : Affine F) (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok Q.down).M)
    (hf : (V).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok Q.down) f = 0) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).freePart.mkQ f = 0 := by
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=Q) a.nonzerodivisor f
  let gx := actualSYReferenceLiteralCokerHom31 k s (Table.degreeZero x)
  have he : gx = 0 := (actualSYReferenceLiteralCokerHom_cls31 k s a x).trans
    ((congrArg ((V).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok Q.down)) hx).trans hf)
  have e := he.trans (actualLiteralCokerProjection_zero31 k s (Q:=Q) a).symm
  have z : Table.degreeZero x = (0 : (ℒ).Hom Q Q 0) :=
    actualLiteralCokerProjection_inj31 k s (Q:=Q) a hEq e
  have h := actualLiteralCoker_coverZero_of_HZero31 k s a x z
  rwa [hx] at h

#print axioms actualLiteralCoker_coverZero_of_originalProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

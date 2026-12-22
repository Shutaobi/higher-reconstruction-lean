import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21

/-! Compare the true frozen ordinary stable cross-Hom quotient on two
original Cokers to literal degree zero. The denominator is read by the
actual dual-exact signed suspension row of the source, not by Θ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F) {X Y : Z2.Label F}

local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
local notation "sHom" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.StableHom
private abbrev literalCokerThroughTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "LQ" => literalCokerThroughTable31 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalCokerThroughOnCycles31 :
    (LQ).ZMap X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
  (sNulls R (s.entryCok X.down).M (s.entryCok Y.down).M).mkQ.toAddMonoidHom.comp
    (originalLiteralCokerAdditive31 s)

variable [Fintype I] [IsLocalRing R]

theorem literalCokerThrough_class_iff_degreeZero31
    (aAff : Affine F) (x y : (LQ).ZMap X Y 0) :
    literalCokerThroughOnCycles31 s x = literalCokerThroughOnCycles31 s y ↔
      Table.degreeZero x = Table.degreeZero y := by
  let A := s.entryCok X.down
  let B := s.entryCok Y.down
  let J := s.literalShiftFreeCoh31 X.down
  let S := s.entryCok (Factor.literalSuspendFactor31 X.down)
  let row : Slice R A.M J.M S.M := literalSignedShiftSlice21 s X aAff
  let N : Submodule R (A.M →ₗ[R] B.M) := sNulls R A.M B.M
  let f : A.M →ₗ[R] B.M := s.onLiteralClosedCoker31 x
  let g : A.M →ₗ[R] B.M := s.onLiteralClosedCoker31 y
  change N.mkQ f = N.mkQ g ↔ Table.degreeZero x = Table.degreeZero y
  constructor
  · intro h
    letI : Module.Free R J.M := literalShiftFreeCoh_freeFromOddRetract21 s X.down
    letI : Module.Finite R J.M := J.finite
    have he : row.Extends R := by
      intro v
      obtain ⟨d,hd⟩ := literalSignedShift_extendsScalar21 s X aAff.nonzerodivisor v
      exact ⟨d,LinearMap.congr_fun hd⟩
    have hN : N = LinearMap.range
        (_root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.restrict B.M row.i) :=
      _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls_eq row he B.M
    have h0 : N.mkQ (f-g) = 0 := by rw [map_sub,h,sub_self]
    have hm : f - g ∈ N := (Submodule.Quotient.mk_eq_zero N).mp h0
    have hv : f - g ∈ LinearMap.range
        (_root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.restrict B.M row.i) := by
      rw [← hN]
      exact hm
    obtain ⟨d,hd⟩ := hv
    have hcomp : f - g = d.comp (literalShiftInclR31 s X.down) := hd.symm
    exact (s.originalLiteralStableCoker_class_iff31 x y aAff.nonzerodivisor).mpr
      ⟨J,literalShiftFreeCoh_projective21 s X.down,literalShiftInclR31 s X.down,d,hcomp⟩
  · intro h
    obtain ⟨M,hM,a,b,hab⟩ := (s.originalLiteralStableCoker_class_iff31 x y aAff.nonzerodivisor).mp h
    letI : Module.Projective R M.M := hM
    exact _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.mkQ_eq_of_finiteProjectiveFactor21
      f g a b hab

#print axioms literalCokerThroughOnCycles31
#print axioms literalCokerThrough_class_iff_degreeZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end

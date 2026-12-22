import HigherReconstruction.DiagonalBRTVActualFoldedResidueMaximalScalar31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableClassRead31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerLinear31

/-! The actual folded residue representative in the literal table
has its actual stable identity annihilated by the maximal ideal.
Take a literal closed lift of the original scalar endomorphism;
faithfulness of the very same canonical Σ and cancellation of the
known original PV imply zero in our exact free-cover quotient.
No nonzero assertion for this identity is used or supplied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000

private abbrev residueStableLiteralTable31 (F : P k I) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => residueStableLiteralTable31 k F
local notation "P₀" => (Z2.fold (point hb))
local notation "X" => s.entryCok (P₀)
local notation "C" => s.actualLiteralEntryCokEvenCover31 (P₀)
local notation "V" => actualSYReferenceSingularity31 k (R:=R)

theorem actualFoldedResidue_coverMaximalScalarZero31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (hF : F ≠ 0) {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (C).freePart.mkQ (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 := by
  let Q : Z2.Label F := ULift.up (P₀)
  let E := actualSYReferenceLiteralCokerFunctor31 k s a
  letI : E.IsEquivalence := hEq
  letI : E.Additive := actualSYReferenceLiteralCokerFunctor_additive31 k s a
  let f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok Q.down).M := r • LinearMap.id
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=Q) a.nonzerodivisor f
  have ex : E.map (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨Q⟩ from Table.degreeZero x) = 0 :=
    (actualSYReferenceLiteralCokerFunctor_read31 k s a x).trans
      ((congrArg ((V).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok Q.down)) hx).trans
        (actualSYReferenceFoldedPV_maximalScalarZero31 k s h hb hF hr))
  have hzero : Table.degreeZero x = (0 : (ℒ).Hom Q Q 0) := by
    apply E.map_injective
    rw [map_zero]
    exact ex
  have z : s.onLiteralClosedCoker31 (0 : (ℒ).ZMap Q Q 0) = 0 := by
    simpa only [sub_self] using
      s.onLiteralClosedCoker_sub31 (0 : (ℒ).ZMap Q Q 0) (0 : (ℒ).ZMap Q Q 0)
  have eq : Table.degreeZero x = Table.degreeZero (0 : (ℒ).ZMap Q Q 0) := by
    change Table.degreeZero x = cls ((ℒ).hom Q Q) 0 0
    rw [map_zero]
    exact hzero
  have res := (s.actualLiteralCokerEndClass_coverQuotient31 x 0 a.nonzerodivisor).mp eq
  rw [hx,z,map_zero] at res
  exact res

#print axioms actualFoldedResidue_coverMaximalScalarZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableClassRead31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerLinear31

/-! Descend a zero of the original canonical Σ to the actual finite
free cover of the SAME literal module. The full/faithful hypothesis
is explicit on this original Σ, not on an arbitrary projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open FormalDiagonalHessian
open DiagonalClasses (cls)
universe u v w v' w'
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000
private abbrev coverZeroLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => coverZeroLiteralTable31 k F

private theorem faithful_mapZero_reflect31 {C : Type v} {D : Type w}
    [Category.{v'} C] [Category.{w'} D] [Preadditive C] [Preadditive D]
    (E : C ⥤ D) [E.Faithful] [E.Additive] {X Y : C} (z : X ⟶ Y)
    (hz : E.map z = 0) : z = 0 := by
  apply E.map_injective
  rw [map_zero]
  exact hz

theorem actualLiteralCoker_coverZero_of_HZero31 {Q : Z2.Label F}
    (a : Affine F) (x : (ℒ).ZMap Q Q 0)
    (hx : Table.degreeZero x = (0 : (ℒ).Hom Q Q 0)) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).freePart.mkQ (s.onLiteralClosedCoker31 x) = 0 := by
  let z : (ℒ).ZMap Q Q 0 := 0
  have hz : s.onLiteralClosedCoker31 z = 0 := by
    simpa only [z,sub_self] using
      s.onLiteralClosedCoker_sub31 (0 : (ℒ).ZMap Q Q 0) (0 : (ℒ).ZMap Q Q 0)
  have hcz : Table.degreeZero z = 0 := map_zero (cls ((ℒ).hom Q Q) 0)
  have hread :=
    (s.actualLiteralCokerEndClass_coverQuotient31 x z a.nonzerodivisor).mp (hx.trans hcz.symm)
  simpa only [hz,map_zero] using hread

theorem actualLiteralCoker_coverZero_of_originalProjection31 {Q : Z2.Label F}
    (a : Affine F) (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok Q.down).M)
    (hf : (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
      (M:=s.entryCok Q.down) (N:=s.entryCok Q.down) f = 0) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).freePart.mkQ f = 0 := by
  let E := actualSYReferenceLiteralCokerFunctor31 k s a
  letI : E.IsEquivalence := hEq
  letI : E.Additive := actualSYReferenceLiteralCokerFunctor_additive31 k s a
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=Q) a.nonzerodivisor f
  let Y : Table.OriginalHZeroObj31 (ℒ) := ⟨Q⟩
  let y : Y ⟶ Y := Table.degreeZero x
  have he : E.map y = 0 :=
    (actualSYReferenceLiteralCokerFunctor_read31 k s a x).trans
      ((congrArg ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
        (M:=s.entryCok Q.down) (N:=s.entryCok Q.down)) hx).trans hf)
  have yzero : y = 0 := faithful_mapZero_reflect31 E y he
  have z := actualLiteralCoker_coverZero_of_HZero31 k s a x yzero
  rwa [hx] at z

#print axioms actualLiteralCoker_coverZero_of_HZero31
#print axioms actualLiteralCoker_coverZero_of_originalProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end

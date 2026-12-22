import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorDerivedAction21
import HigherReconstruction.DiagonalEnhancementCenter

/-! The actual closed Match and its inverse class move the
degree-zero strict scalar class. Read its zero value as an actual
signed degree-minus-one boundary on the other literal label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Strict
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}

theorem minusOneBoundary_of_match21 (s : L.Strict) {X Y : S}
    (m : L.Match X Y) (h : L.DegreeMinusOneBoundary21 X (s.z X).val) :
    L.DegreeMinusOneBoundary21 Y (s.z Y).val := by
  let c := s.jet.center
  have hX : c.val X = 0 :=
    (degreeZero_iff_degreeMinusOneBoundary21 L X (s.z X)).mpr h
  have hY : c.val Y = 0 := c.vanishes m hX
  exact (degreeZero_iff_degreeMinusOneBoundary21 L Y (s.z Y)).mp hY

#print axioms minusOneBoundary_of_match21
end HigherReconstruction.PointRecovery.Morita.Table.Strict
end

import HigherReconstruction.DiagonalBRTVTableDegreeMinusOneBoundary21
import HigherReconstruction.DiagonalBRTVLiteralFunctionalBoundary21

/-! The raw input and its native output at the same arbitrary literal
label. Use the specified coefficient map itself as a parameter. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K]
variable {I : Type w} {F : MvPowerSeries I k}

private abbrev degreeMinusOneCertTable21 (F : MvPowerSeries I k) :=
  (literal (algebraMap k (MvPowerSeries I k)) F).dg

structure LiteralDegreeMinusOneBoundaryCertificate21 (ι : k →+* K) (Q : Label F)
    (z : ((degreeMinusOneCertTable21 F).hom Q Q).X 0) where
  slot : Q.down.size.entries Q.down.size (MvPowerSeries I K) (-1)
  signed :
    Q.down.D.map (MvPowerSeries.map ι) * slot.val -
      twist (-1) (slot.val * Q.down.D.map (MvPowerSeries.map ι)) =
      (raw (algebraMap k (MvPowerSeries I k)) (q:=Q) (r:=Q) (n:=0) z).map
        (MvPowerSeries.map ι)

theorem LiteralDegreeMinusOneBoundaryCertificate21.reflect21
    {ι : k →+* K} {Q : Label F} {z : ((degreeMinusOneCertTable21 F).hom Q Q).X 0}
    (cert : LiteralDegreeMinusOneBoundaryCertificate21 ι Q z) :
    (degreeMinusOneCertTable21 F).DegreeMinusOneBoundary21 Q z := by
  letI : Algebra k K := ι.toAlgebra
  exact literalFunctionalBoundary_reflect21 (k:=k) (K:=K) (I:=I) (F:=F)
    Q Q (-1) z cert.slot cert.signed

#print axioms LiteralDegreeMinusOneBoundaryCertificate21
#print axioms LiteralDegreeMinusOneBoundaryCertificate21.reflect21
end HigherReconstruction.PointRecovery.Morita.Z2
end

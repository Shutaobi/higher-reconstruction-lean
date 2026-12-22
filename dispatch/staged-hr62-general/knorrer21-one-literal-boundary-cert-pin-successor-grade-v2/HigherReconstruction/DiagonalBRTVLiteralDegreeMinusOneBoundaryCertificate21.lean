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
  let φ := algebraMap k (MvPowerSeries I k)
  let C := (degreeMinusOneCertTable21 F).hom Q Q
  have e : (-1 : ℤ) + 1 = 0 := rfl
  let z' : C.X ((-1 : ℤ) + 1) := cast (congrArg C.X e.symm) z
  have hraw : raw φ (q:=Q) (r:=Q) (n:=(-1+1)) z' = raw φ (q:=Q) (r:=Q) (n:=0) z := rfl
  have hι : algebraMap k K = ι := rfl
  have hs : Q.down.D.map (MvPowerSeries.map (algebraMap k K)) * cert.slot.val -
      twist (-1) (cert.slot.val * Q.down.D.map (MvPowerSeries.map (algebraMap k K))) =
      (raw φ (q:=Q) (r:=Q) (n:=(-1+1)) z').map (MvPowerSeries.map (algebraMap k K)) := by
    rw [hι,hraw]
    exact cert.signed
  obtain ⟨h,hh⟩ := literalFunctionalBoundary_reflect21 (k:=k) (K:=K) (I:=I) (F:=F)
    Q Q (-1) z' cert.slot hs
  exact ⟨h,hh⟩

#print axioms LiteralDegreeMinusOneBoundaryCertificate21
#print axioms LiteralDegreeMinusOneBoundaryCertificate21.reflect21
end HigherReconstruction.PointRecovery.Morita.Z2
end

import D5ActualKMChainSimpleWallLineContraction
import D5ActualKMChainSimpleWallOriginalRawFactorCoordinates
import D5ActualNativeRelativeP1ChartScalarRead

/-! The original jth projective factor restricted to either of its
actual wall-line legs is the ordinary scalar change of that same
standard affine open. Both its variable and coefficient maps are fixed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalSecondSixthGlue HROriginalKMNamedSixFaithfulTarget
open HROriginalKMPrincipalRingScheme HROriginalRawFiveGenerators
open HROriginalKMOriginalRawAmbientOverPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

omit [CharZero K] in
theorem actualKMChainSimpleWallRawPoint_over_wire :
    actualKMChainSimpleWallPointToWire K j ≫ originalWireSurfaceToPolynomial K =
      exactSpecMap (actualKMChainSimpleWallRawPointRead K j) := by
  change exactSpecMap (actualKMChainSimpleWallWirePointRead K j) ≫
      exactSpecMap (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)) = _
  simp only [actualKMChainSimpleWallRawPointRead, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem actualKMChainSimpleWallRawFactor_affine (right : Bool) :
    exactSpecMap ((nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)).comp
        (actualKMChainSimpleWallPivotRead K j right)) ≫
      literalSixChartIncl K (some (actualKMChainSimpleWallPivotIndex j right)) ≫
        actualKMChainSimpleWallRawFactor K j =
    lineInclude (ActualKMChainSimpleWallBase K j) right ≫
      lineStandardBaseChangeMap (actualKMChainSimpleWallRawPointRead K j) := by
  let R := HROriginalWireBase.Raw K
  let B := ActualKMChainSimpleWallBase K j
  let r := actualKMChainSimpleWallPivotIndex j right
  let q : EAt K r →+* LineAffineRing B :=
    (nativeOrdinaryLinePolynomialRead B).comp (actualKMChainSimpleWallPivotRead K j right)
  let v : R →+* LineAffineRing B := q.comp (actualCanonicalVRawPivotCoefficients K r)
  let test := lineTestChart v (lineX B) ≫ lineInclude R right
  have hx : q (actualCanonicalVRawPivotSlot K r (some j)) = lineX B :=
    actualKMChainSimpleWallRawFactor_coordinate K j right
  have hm : actualCanonicalVRawPivotMark r (some j) = right :=
    actualKMChainSimpleWallRawFactor_mark j right
  have hp : exactSpecMap q ≫ literalSixChartIncl K (some r) ≫ actualKMChainSimpleWallRawFactor K j =
      test := by
    calc
      _ = exactSpecMap q ≫
          (lineTestChart (actualCanonicalVRawPivotCoefficients K r) (actualCanonicalVRawPivotSlot K r (some j)) ≫
            lineInclude R (actualCanonicalVRawPivotMark r (some j))) :=
        congrArg (fun f => exactSpecMap q ≫ f) (actualKMChainSimpleWallRawFactor_pivot K j r)
      _ = _ := by
        simpa only [test, v, hx, hm] using lineTestFactor_natural q (actualCanonicalVRawPivotCoefficients K r)
          (actualCanonicalVRawPivotSlot K r (some j)) (actualCanonicalVRawPivotMark r (some j))
  have hb : test ≫ lineToBase R =
      exactSpecMap ((MvPolynomial.C : B →+* LineAffineRing B).comp (actualKMChainSimpleWallRawPointRead K j)) := by
    calc
      _ = (exactSpecMap q ≫ literalSixChartIncl K (some r) ≫ actualKMChainSimpleWallRawFactor K j) ≫
            lineToBase R := congrArg (fun f => f ≫ lineToBase R) hp.symm
      _ = (exactSpecMap q ≫ literalSixChartIncl K (some r) ≫ originalSixWireProjection K) ≫
          originalWireSurfaceToPolynomial K := by
        simp only [Category.assoc]
        exact congrArg (fun f : literalSixChartScheme K ⟶ Spec (CommRingCat.of R) =>
          exactSpecMap q ≫ literalSixChartIncl K (some r) ≫ f)
          (actualKMChainSimpleWallRawFactor_over_wire K j)
      _ = (lineAffineToBase B ≫ actualKMChainSimpleWallPointToWire K j) ≫
          originalWireSurfaceToPolynomial K :=
        congrArg (fun f => f ≫ originalWireSurfaceToPolynomial K) (actualKMChainSimpleWallWire_affine K j right)
      _ = _ := by
        rw [Category.assoc, actualKMChainSimpleWallRawPoint_over_wire]
        simp only [lineAffineToBase, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact hp.trans (actualLineTestFactor_standard_of_its_base
    (actualKMChainSimpleWallRawPointRead K j) v right hb)

#print axioms actualKMChainSimpleWallRawPoint_over_wire
#print axioms actualKMChainSimpleWallRawFactor_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

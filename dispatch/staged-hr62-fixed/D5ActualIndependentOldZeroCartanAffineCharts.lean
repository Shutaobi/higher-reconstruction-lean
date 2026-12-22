import D5ActualIndependentOldZeroCartanChartOverCartan
import D5ActualOriginalOldResidualZeroCartanPolynomial
import D5ActualOriginalOldSixthZeroCartanPushout

/-! Exact affine presentations of the same six zero-Cartan chart
schemes. Five are the original residual polynomial planes; the other
is the original sixth principal open in the polynomial plane. Both
legs of every original Cartesian square are preserved. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual W4Universal HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
open HROriginalPublishedIndependentCartan
universe u
variable (K : Type u) [Field K] [CharZero K]

def independentOldZeroCartanAffineRing : Option (Fin 5) → CommRingCat.{u}
  | none => .of (OriginalOldSixthZeroCartanPolynomialOpen K)
  | some _ => .of (MvPolynomial Bool K)

def independentOldZeroCartanAffineToOld : (a : Option (Fin 5)) →
    Spec (independentOldZeroCartanAffineRing K a) ⟶ Spec (originalSixChartRing K a)
  | none => exactSpecMap (originalOldSixthZeroCartanRead K)
  | some r => exactSpecMap (originalOldResidualZeroCartanRead K r)

def independentOldZeroCartanAffineToField : (a : Option (Fin 5)) →
    Spec (independentOldZeroCartanAffineRing K a) ⟶ Spec (CommRingCat.of K)
  | none => exactSpecMap (originalOldSixthZeroCartanPolynomialScalar K)
  | some _ => exactSpecMap (MvPolynomial.C : K →+* MvPolynomial Bool K)

theorem independentOldZeroCartanAffine_isPullback (a : Option (Fin 5)) :
    IsPullback (independentOldZeroCartanAffineToOld K a) (independentOldZeroCartanAffineToField K a)
      (Spec.map (independentOldCartanChartScalar K a)) (exactSpecMap (originalCartanOrigin K)) := by
  cases a with
  | none => exact nativeSpec_of_ring_pushout (originalOldSixthZeroCartan_isPushout K)
  | some r => exact nativeSpec_of_ring_pushout (originalOldResidualZeroCartan_isPushout K r).flip

def independentOldZeroCartanAffineIso (a : Option (Fin 5)) :
    Spec (CommRingCat.of (IndependentOldZeroCartanChartRing K a)) ≅
      Spec (independentOldZeroCartanAffineRing K a) :=
  (independentOldZeroCartanChart_overOriginalCartan K a).isoIsPullback _ _
    (independentOldZeroCartanAffine_isPullback K a)

theorem independentOldZeroCartanAffineIso_reads (a : Option (Fin 5)) :
    (independentOldZeroCartanAffineIso K a).hom ≫ independentOldZeroCartanAffineToOld K a =
      independentOldZeroCartanChartToOld K a ∧
    (independentOldZeroCartanAffineIso K a).hom ≫ independentOldZeroCartanAffineToField K a =
      independentOldZeroCartanChartToBase K a ≫ exactSpecMap (originalWireZeroCartanConstant K) :=
  ⟨IsPullback.isoIsPullback_hom_fst (independentOldZeroCartanChart_overOriginalCartan K a)
      (independentOldZeroCartanAffine_isPullback K a),
    IsPullback.isoIsPullback_hom_snd (independentOldZeroCartanChart_overOriginalCartan K a)
      (independentOldZeroCartanAffine_isPullback K a)⟩

#print axioms independentOldZeroCartanAffine_isPullback
#print axioms independentOldZeroCartanAffineIso
#print axioms independentOldZeroCartanAffineIso_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

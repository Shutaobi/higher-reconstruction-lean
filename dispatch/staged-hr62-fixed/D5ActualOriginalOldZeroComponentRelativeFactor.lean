import D5ActualOriginalOldZeroComponentFactor
import D5ActualOriginalOldZeroRelativeProjectiveFactor
import D5ActualMarkedP1StandardBaseMapComp

/-! On the five literal exceptional components of the old Cartan-zero
resolution, the five relative maps are the original marked ground-field
factor maps followed by the exact zero-Cartan origin base-change arrow.
This fixes the geometric maps for an O(1) pullback; it does not identify
any selected bundle or its determinant. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMMarkedP1 HROriginalPublishedCompletedAmbient HROriginalPublishedNamedFibre
open HROriginalKMPrincipalRingScheme
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalOldZeroPolynomialOrigin_matches_completed :
    (originalWireZeroOriginRead K).comp (originalOldZeroPolynomialScalar K) =
      (residue c).comp (completedAmbientBaseRead K c i hi) := by
  apply RingHom.ext
  intro p
  exact DFunLike.congr_fun (originalWireZeroOriginRead_same_completed_residue K c i hi)
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) p)

theorem actualKMClosedComponent_reads_oldZeroRelativeFactor (j a : Option (Fin 4)) :
    (actualKMComponentLineToClosed K c i hi a ≫ actualCompletedKappaToIndependentOldZero K c i hi) ≫
      originalOldZeroRelativeFactor K j =
    actualKMComponentFactorProjection K c i hi j a ≫
      lineStandardBaseChangeMap (originalWireZeroOriginRead K) := by
  let l := actualKMComponentLineToClosed K c i hi a
  let u := actualCompletedKappaToIndependentOldZero K c i hi
  let f := actualKMComponentFactorProjection K c i hi j a
  change (l ≫ u) ≫ originalOldZeroRelativeFactor K j =
    f ≫ lineStandardBaseChangeMap (originalWireZeroOriginRead K)
  apply (lineStandardBaseChange_isPullback (originalOldZeroPolynomialScalar K)).hom_ext
  · calc
      _ = f ≫ lineStandardBaseChangeMap (residue c) ≫
          lineStandardBaseChangeMap (completedAmbientBaseRead K c i hi) := by
        rw [Category.assoc, originalOldZeroRelativeFactor_reads_raw]
        exact actualKMClosedComponent_reads_originalOldFactor K c i hi j a
      _ = _ := by
        simp only [Category.assoc, lineStandardBaseChangeMap_comp,
          originalOldZeroPolynomialOrigin_matches_completed K c i hi]
  · have hf : f ≫ lineToBase K = l ≫ publishedCompletedFieldFibre_toField K c i hi (residue c) := by
      change actualKMComponentFactorProjection K c i hi j a ≫ lineToBase K = _
      rw [actualKMComponentFactorProjection, Category.assoc, actualCompletedClosedFactor_reads_field]
    calc
      _ = (l ≫ u) ≫ independentOldZeroCartanToBase K := by
        rw [Category.assoc, originalOldZeroRelativeFactor_reads_base]
      _ = l ≫ (publishedCompletedFieldFibre_toField K c i hi (residue c) ≫
          independentOldZeroClosedOriginPoint K) := by
        rw [Category.assoc, actualCompletedKappaToIndependentOldZero_reads_base]
      _ = (f ≫ lineToBase K) ≫ exactSpecMap (originalWireZeroOriginRead K) := by
        rw [hf, Category.assoc, independentOldZeroClosedOriginPoint]
      _ = _ := by simp only [Category.assoc, lineStandardBaseChangeMap_toBase]

#print axioms originalOldZeroPolynomialOrigin_matches_completed
#print axioms actualKMClosedComponent_reads_oldZeroRelativeFactor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end

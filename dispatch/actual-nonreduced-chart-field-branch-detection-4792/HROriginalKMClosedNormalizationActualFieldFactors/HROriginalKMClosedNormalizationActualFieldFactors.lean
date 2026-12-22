import HROriginalKMCechFieldBranchTwoThree
import HROriginalKMClosedNormalizationBranchKernel
import HROriginalKMClosedFirstRatioTorusLocalClosed

/-! Each field-valued read on an actual V chart factors over one
of the normalization branches on that very chart. The two outer
charts, the ordinary-origin chart, and the two translated-node
charts use their exact original local section profiles. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedSixthMixedLaurent HigherReconstruction.HROriginalKMCechFieldBranch
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualNormalizationFieldFactorChartRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem actualClosedVOuterFieldFactor {F : Type u} [Field F] (r : Fin 5) (hr : r=0 ∨ r=4)
    (f : ClosedVField K c i hi r →+* Polynomial K) (hs : Function.Surjective f)
    (hf : ∀ P, f (closedVActualPolynomialRead K c i hi r P) = closedVAxisRead K (closedVOuterKilledAxis r) 0 P)
    (m : ClosedVField K c i hi r →+* F) :
    (∃ f' : Polynomial K →+* F, f'.comp f = m) ∨
      (∃ t : ClosedVReferenceTorus K →+* F, t.comp (closedFirstRatioFromV K c i hi r) = m) :=
  closedFieldFactor_two f (closedFirstRatioFromV K c i hi r) hs (closedFirstRatioFromV_surjective K c i hi r (hr.imp id Or.inr))
    (closedVOuterNormalization_kernel_nil K c i hi r hr f hf) m

theorem actualClosedVOriginFieldFactor {F : Type u} [Field F] (m : ClosedVField K c i hi 1 →+* F) :
    (∃ f' : Polynomial K →+* F, f'.comp (closedVActualRightBranch K c i hi 0) = m) ∨
      (∃ f' : Polynomial K →+* F, f'.comp (closedVActualLeftBranch K c i hi 1) = m) ∨
      (∃ t : ClosedVReferenceTorus K →+* F, t.comp (closedFirstRatioFromV K c i hi 1) = m) :=
  closedFieldFactor_three (closedVActualRightBranch K c i hi 0) (closedVActualLeftBranch K c i hi 1)
    (closedFirstRatioFromV K c i hi 1) (closedVActualRightBranch_surjective K c i hi 0)
    (closedVActualLeftBranch_surjective K c i hi 1)
    (closedFirstRatioFromV_surjective K c i hi 1 (Or.inr (Or.inl rfl)))
    (closedVOriginNormalization_kernel_nil K c i hi) m

theorem actualClosedVTwoFieldFactor {F : Type u} [Field F] (m : ClosedVField K c i hi 2 →+* F) :
    (∃ f' : Polynomial K →+* F, f'.comp (closedVActualLeftBranch K c i hi 2) = m) ∨
      (∃ f' : Polynomial K →+* F, f'.comp (closedVActualRightBranch K c i hi 1) = m) ∨
      (∃ f' : Polynomial K →+* F, f'.comp (closedVActualTranslatedTwo K c i hi) = m) := by
  apply closedFieldFactor_three _ _ _ (closedVActualLeftBranch_surjective K c i hi (2 : Fin 4))
    (closedVActualRightBranch_surjective K c i hi 1) (closedVActualTranslatedTwo_surjective K c i hi) _ m
  exact closedVNodalNormalization_kernel_nil K c i hi true
    (closedVActualLeftBranch K c i hi 2) (closedVActualRightBranch K c i hi 1) (closedVActualTranslatedTwo K c i hi)
    (closedVActualBranchRead_poly K c i hi 2 _ _) (closedVActualBranchRead_poly K c i hi 2 _ _)
    (closedVActualBranchRead_poly K c i hi 2 _ _)

theorem actualClosedVThreeFieldFactor {F : Type u} [Field F] (m : ClosedVField K c i hi 3 →+* F) :
    (∃ f' : Polynomial K →+* F, f'.comp (closedVActualRightBranch K c i hi 2) = m) ∨
      (∃ f' : Polynomial K →+* F, f'.comp (closedVActualLeftBranch K c i hi 3) = m) ∨
      (∃ f' : Polynomial K →+* F, f'.comp (closedVActualTranslatedThree K c i hi) = m) := by
  apply closedFieldFactor_three _ _ _ (closedVActualRightBranch_surjective K c i hi (2 : Fin 4))
    (closedVActualLeftBranch_surjective K c i hi 3) (closedVActualTranslatedThree_surjective K c i hi) _ m
  exact closedVNodalNormalization_kernel_nil K c i hi false
    (closedVActualRightBranch K c i hi 2) (closedVActualLeftBranch K c i hi 3) (closedVActualTranslatedThree K c i hi)
    (closedVActualBranchRead_poly K c i hi 3 _ _) (closedVActualBranchRead_poly K c i hi 3 _ _)
    (closedVActualBranchRead_poly K c i hi 3 _ _)

#print axioms actualClosedVOuterFieldFactor
#print axioms actualClosedVOriginFieldFactor
#print axioms actualClosedVTwoFieldFactor
#print axioms actualClosedVThreeFieldFactor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization

import HROriginalKMClosedVActualPolynomialRead
import HROriginalKMActualClosedVNilAnnihilator
import HROriginalKMSecondVAtlasPairs

/-! The original V/V pair's two v restrictions are equal on the
genuine closed fibre, all ordered pairs. The overlap is not
fitted from Laurent coordinates independently on the two sides. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalKMClosedAdjacentVPair HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualOldVPair_read_v (r s : Fin 5) :
    (originalSixPairFstRing K (some r) (some s)).hom (eAtCoeff K r (MvPolynomial.X none)) =
      (originalSixPairSndRing K (some r) (some s)).hom (eAtCoeff K s (MvPolynomial.X none)) := by
  let a := MvPolynomial.X (none : Option (Fin 5)) : Cartan K
  have h (j : Fin 5) (J : Finset (Fin 4)) :
      localizedResidualSigma K j J (openSwitchedPivot K j J (eAtCoeff K j a)) = gCoeff K a := by
    rw [localizedResidualSigma_read]
    have w := DFunLike.congr_fun (oldV_all_residual_comp K j) (oldVCoeff K a)
    change residualSigma K j (oldToResidual K j (oldVCoeff K a)) = _ at w
    rwa [oldToResidual_C] at w
  change openSwitchedPivot K r (slotBand r s) (eAtCoeff K r a) =
    vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) (eAtCoeff K s a))
  apply localizedResidualSigma_injective K r (slotBand r s)
  rw [vAtlasTRing_dense, h r, h s]

variable (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualPairCommonRatio (r s : Fin 5) :
    originalSixFieldPairFst K c i hi (residue c) (some r) (some s) (originalClosedVFibre_v K c i hi r) =
      originalSixFieldPairSnd K c i hi (residue c) (some r) (some s) (originalClosedVFibre_v K c i hi s) := by
  let q := originalSixSurfacePair K (some r) (some s)
  let j := originalChartFieldFibre_oldWireRead c q i hi (residue c)
  have h₀ : originalSixFieldPairFst K c i hi (residue c) (some r) (some s) (originalClosedVFibre_v K c i hi r) =
      j ((originalSixPairFstRing K (some r) (some s)).hom (eAtCoeff K r (MvPolynomial.X none))) :=
    originalChartFieldFibreMap_old c (originalSixSurfaceWhole K (some r)) q
      (originalSixPairFstRing K (some r) (some s)).hom rfl i hi (residue c) _
  have h₁ : originalSixFieldPairSnd K c i hi (residue c) (some r) (some s) (originalClosedVFibre_v K c i hi s) =
      j ((originalSixPairSndRing K (some r) (some s)).hom (eAtCoeff K s (MvPolynomial.X none))) :=
    originalChartFieldFibreMap_old c (originalSixSurfaceWhole K (some s)) q
      (originalSixPairSndRing K (some r) (some s)).hom (originalSixSurfacePair_snd K (some r) (some s)) i hi (residue c) _
  exact h₀.trans ((congrArg j (actualOldVPair_read_v K r s)).trans h₁.symm)

#print axioms closedVActualPairCommonRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization

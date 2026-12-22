import D5ActualKMSpinPlusWallWirePoint

/-! The actual fixed Wire point of the fifth line is over the literal
plus-spin simple-root quotient of the original Cartan ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusWallCoeff_B :
    (actualKMSpinPlusWallCoeff K).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom =
      Polynomial.C.comp (actualKMSpinPlusWallRead K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.rename_C, actualKMSpinPlusWallCoeff, MvPolynomial.eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, MvPolynomial.rename_X, actualKMSpinPlusWallCoeff_X, actualKMSpinPlusCartanVariable]

variable [CharZero K]

theorem actualKMSpinPlusWallWirePointRead_Cartan :
    (actualKMSpinPlusWallWirePointRead K).comp (originalBToSurface K) = actualKMSpinPlusWallRead K := by
  apply RingHom.ext
  intro a
  let z := (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a
  have hO : originalPivotSurfaceScalar K 2 (originalBToSurface K a) =
      oldToResidual K 2 (oldVCoeff K z) := by
    change oldToResidual K 2
      (((actualFirstVCutEquiv K).toRingHom.comp ((vRead K).comp (originalBToSurface K))) a) = _
    simp only [firstVNormalized_reads_Cartan]
  have h := DFunLike.congr_fun (actualKMSpinPlusWallOriginalVPivotWirePoint K) (originalBToSurface K a)
  change actualKMSpinPlusWallPivotRead K (originalPivotSurfaceScalar K 2 (originalBToSurface K a)) =
    Polynomial.C (actualKMSpinPlusWallWirePointRead K (originalBToSurface K a)) at h
  rw [hO, oldToResidual_C, actualKMSpinPlusWallPivotRead_coeff] at h
  exact Polynomial.C_injective (h.symm.trans (DFunLike.congr_fun (actualKMSpinPlusWallCoeff_B K) a))

theorem actualKMSpinPlusWallWirePointRead_surjective :
    Function.Surjective (actualKMSpinPlusWallWirePointRead K) := by
  intro a
  obtain ⟨z, hz⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (actualKMSpinPlusWallRead K)) a
  refine ⟨originalBToSurface K z, ?_⟩
  exact (DFunLike.congr_fun (actualKMSpinPlusWallWirePointRead_Cartan K) z).trans hz

#print axioms actualKMSpinPlusWallWirePointRead_Cartan
#print axioms actualKMSpinPlusWallWirePointRead_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

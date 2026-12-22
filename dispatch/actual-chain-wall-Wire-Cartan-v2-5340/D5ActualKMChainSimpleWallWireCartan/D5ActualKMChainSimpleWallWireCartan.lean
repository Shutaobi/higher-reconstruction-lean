import D5ActualKMChainSimpleWallWirePointRead

/-! The fixed genuine Wire point of the adjacent wall curves has
Cartan scalar exactly the quotient by that same marked simple root. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

private theorem actualKMChainSimpleWallCoeff_B (j : Fin 4) :
    (actualKMChainSimpleWallCoeff K j).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom =
      Polynomial.C.comp (actualKMChainSimpleWallRead K j) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have hr : (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom (MvPolynomial.C a) =
        (MvPolynomial.C a : W4Universal.Cartan K) := MvPolynomial.rename_C _ _
    have hc : actualKMChainSimpleWallCoeff K j (MvPolynomial.C a : W4Universal.Cartan K) =
        Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.C a)) :=
      MvPolynomial.eval₂Hom_C _ _ _
    exact (congrArg (fun z : W4Universal.Cartan K => actualKMChainSimpleWallCoeff K j z) hr).trans hc
  · intro a
    have hr : (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom (MvPolynomial.X a) =
        (MvPolynomial.X (some a) : W4Universal.Cartan K) := MvPolynomial.rename_X _ _
    have hx : actualKMChainSimpleWallCoeff K j (MvPolynomial.X (some a)) =
        Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.X a)) :=
      actualKMChainSimpleWallCoeff_X K j (some a)
    exact (congrArg (fun z : W4Universal.Cartan K => actualKMChainSimpleWallCoeff K j z) hr).trans hx

theorem actualKMChainSimpleWallWirePointRead_Cartan (j : Fin 4) :
    (actualKMChainSimpleWallWirePointRead K j).comp (originalBToSurface K) = actualKMChainSimpleWallRead K j := by
  apply RingHom.ext
  intro a
  change actualKMChainSimpleWallOldVPoint K j
    (((actualFirstVCutEquiv K).toRingHom.comp ((vRead K).comp (originalBToSurface K))) a) = _
  rw [firstVNormalized_reads_Cartan]
  let b := (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom a
  change Polynomial.evalRingHom 0 (actualKMChainSimpleWallOldRead K j false (oldVCoeff K b)) = _
  rw [actualKMChainSimpleWallOldRead_coeff]
  have h := DFunLike.congr_fun (actualKMChainSimpleWallCoeff_B K j) a
  change actualKMChainSimpleWallCoeff K j b = Polynomial.C (actualKMChainSimpleWallRead K j a) at h
  rw [h]
  exact Polynomial.eval_C

#print axioms actualKMChainSimpleWallWirePointRead_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

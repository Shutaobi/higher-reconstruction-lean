import D5ActualOriginalWireZeroPolynomialForward

/-! The three actual old wire coordinates define a polynomial section of
the zero specialization before imposing the hypersurface equation. Its
other composite is the original two-step quotient (all five b_i zero),
not the identity before imposing the Cartan equations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def originalWireZeroCoeffSection : OriginalWireZeroCoeff K →+* HROriginalWireBase.Coeff K :=
  (MvPolynomial.rename (fun _ : Unit => (none : Option (Fin 5)))).toRingHom

def originalWireZeroRawSection : OriginalWireZeroRaw K →+* HROriginalWireBase.Raw K :=
  MvPolynomial.map (originalWireZeroCoeffSection K)

theorem originalWireZeroCoeffRead_section :
    (originalWireZeroCoeffRead K).comp (originalWireZeroCoeffSection K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [originalWireZeroCoeffSection, originalWireZeroCoeffRead]
  · intro j
    cases j
    simp [originalWireZeroCoeffSection, originalWireZeroCoeffRead]

theorem originalWireZeroRawRead_section :
    (originalWireZeroRawRead K).comp (originalWireZeroRawSection K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalWireZeroRawRead K (originalWireZeroRawSection K (MvPolynomial.C a)) = MvPolynomial.C a
    simp only [originalWireZeroRawRead, originalWireZeroRawSection, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun (originalWireZeroCoeffRead_section K) a)
  · intro j
    simp only [RingHom.comp_apply, originalWireZeroRawRead, originalWireZeroRawSection,
      MvPolynomial.map_X, RingHom.id_apply]

def originalWireZeroMapOldRaw : HROriginalWireBase.Raw K →+* OriginalWireZeroCartanRing K :=
  (originalWireZeroCartanQuotient K).comp (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

def originalWireZeroPolynomialBackRaw : OriginalWireZeroRaw K →+* OriginalWireZeroCartanRing K :=
  (originalWireZeroMapOldRaw K).comp (originalWireZeroRawSection K)

private theorem coeffBackRead :
    ((originalWireZeroMapOldRaw K).comp
      (MvPolynomial.C : HROriginalWireBase.Coeff K →+* HROriginalWireBase.Raw K)).comp
      ((originalWireZeroCoeffSection K).comp (originalWireZeroCoeffRead K)) =
    (originalWireZeroMapOldRaw K).comp MvPolynomial.C := by
  let q := originalWireZeroMapOldRaw K
  apply MvPolynomial.ringHom_ext
  · intro a
    change q (MvPolynomial.C (originalWireZeroCoeffSection K (originalWireZeroCoeffRead K (MvPolynomial.C a)))) =
      q (MvPolynomial.C (MvPolynomial.C a))
    simp [originalWireZeroCoeffSection, originalWireZeroCoeffRead]
  · intro j
    cases j with
    | none =>
      change q (MvPolynomial.C (originalWireZeroCoeffSection K (originalWireZeroCoeffRead K (HROriginalWireBase.z K)))) =
        q (MvPolynomial.C (HROriginalWireBase.z K))
      rw [originalWireZeroCoeff_reads_z]
      simp [originalWireZeroCoeffSection, HROriginalWireBase.z]
    | some j =>
      change q (MvPolynomial.C (originalWireZeroCoeffSection K (originalWireZeroCoeffRead K (HROriginalWireBase.root K j)))) =
        q (MvPolynomial.C (HROriginalWireBase.root K j))
      have hzero : q (MvPolynomial.C (HROriginalWireBase.root K j)) = 0 := by
        change originalWireZeroCartanQuotient K
          (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (HROriginalWireBase.root K j))) = 0
        rw [← originalCartanAtom_reads_originalWireRaw]
        exact originalWireZeroCartanQuotient_kills K j
      simpa only [originalWireZeroCoeff_kills_root, map_zero] using hzero.symm

theorem originalWireZeroPolynomialBackRaw_reads_raw :
    (originalWireZeroPolynomialBackRaw K).comp (originalWireZeroRawRead K) =
      originalWireZeroMapOldRaw K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalWireZeroMapOldRaw K (originalWireZeroRawSection K
      (originalWireZeroRawRead K (MvPolynomial.C a))) = originalWireZeroMapOldRaw K (MvPolynomial.C a)
    simp only [originalWireZeroRawRead, originalWireZeroRawSection, MvPolynomial.map_C]
    exact DFunLike.congr_fun (coeffBackRead K) a
  · intro j
    change originalWireZeroMapOldRaw K (originalWireZeroRawSection K
      (originalWireZeroRawRead K (MvPolynomial.X j))) = originalWireZeroMapOldRaw K (MvPolynomial.X j)
    simp only [originalWireZeroRawRead, originalWireZeroRawSection, MvPolynomial.map_X]

#print axioms originalWireZeroCoeffRead_section
#print axioms originalWireZeroRawRead_section
#print axioms originalWireZeroPolynomialBackRaw_reads_raw
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

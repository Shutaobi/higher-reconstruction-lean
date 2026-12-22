import D5ActualOriginalWireZeroPolynomialRawSection

/-! The zero-Cartan affine base of the independent old graph is
literally the D5 polynomial hypersurface in the original Wire
coordinates. Both maps are constructed on the actual quotients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

theorem originalWireZeroPolynomialBackRaw_kills_equation :
    originalWireZeroPolynomialBackRaw K (originalWireZeroEquation K) = 0 := by
  rw [← originalWireZeroRaw_reads_equation]
  have h := DFunLike.congr_fun (originalWireZeroPolynomialBackRaw_reads_raw K) (HROriginalWireBase.equation K)
  change originalWireZeroPolynomialBackRaw K (originalWireZeroRawRead K (HROriginalWireBase.equation K)) =
    originalWireZeroMapOldRaw K (HROriginalWireBase.equation K) at h
  rw [h]
  change originalWireZeroCartanQuotient K
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (HROriginalWireBase.equation K)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]

def originalWireZeroPolynomialToOld : OriginalWireZeroPolynomialRing K →+* OriginalWireZeroCartanRing K :=
  Ideal.Quotient.lift (originalWireZeroPolynomialIdeal K) (originalWireZeroPolynomialBackRaw K) (by
    have hle : originalWireZeroPolynomialIdeal K ≤ RingHom.ker (originalWireZeroPolynomialBackRaw K) := by
      apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact RingHom.mem_ker.mpr (originalWireZeroPolynomialBackRaw_kills_equation K)
    exact fun _ hx => hle hx)

theorem originalWireZeroPolynomialToOld_reads_raw (x : OriginalWireZeroRaw K) :
    originalWireZeroPolynomialToOld K (originalWireZeroPolynomialQuotient K x) =
      originalWireZeroPolynomialBackRaw K x := rfl

theorem originalWireZeroPolynomialToOld_leftInverse :
    Function.LeftInverse (originalWireZeroPolynomialToOld K) (originalWireZeroToPolynomial K) := by
  intro a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective :
    Function.Surjective (originalWireZeroCartanQuotient K)) a
  obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective :
    Function.Surjective (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))) b
  exact (congrArg (originalWireZeroPolynomialToOld K) (originalWireZeroToPolynomial_reads_raw K x)).trans
    ((originalWireZeroPolynomialToOld_reads_raw K (originalWireZeroRawRead K x)).trans
      (DFunLike.congr_fun (originalWireZeroPolynomialBackRaw_reads_raw K) x))

theorem originalWireZeroPolynomialToOld_rightInverse :
    Function.RightInverse (originalWireZeroPolynomialToOld K) (originalWireZeroToPolynomial K) := by
  intro a
  obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective :
    Function.Surjective (originalWireZeroPolynomialQuotient K)) a
  have mid : originalWireZeroToPolynomial K (originalWireZeroPolynomialBackRaw K x) =
      originalWireZeroPolynomialQuotient K (originalWireZeroRawRead K (originalWireZeroRawSection K x)) :=
    originalWireZeroToPolynomial_reads_raw K (originalWireZeroRawSection K x)
  exact (congrArg (originalWireZeroToPolynomial K) (originalWireZeroPolynomialToOld_reads_raw K x)).trans
    (mid.trans (congrArg (originalWireZeroPolynomialQuotient K)
      (DFunLike.congr_fun (originalWireZeroRawRead_section K) x)))

def originalWireZeroPolynomialEquiv : OriginalWireZeroCartanRing K ≃+* OriginalWireZeroPolynomialRing K :=
  RingEquiv.ofBijective (originalWireZeroToPolynomial K)
    ⟨(originalWireZeroPolynomialToOld_leftInverse K).injective, (originalWireZeroPolynomialToOld_rightInverse K).surjective⟩

theorem originalWireZeroPolynomialEquiv_reads (x : HROriginalWireBase.Raw K) :
    originalWireZeroPolynomialEquiv K (originalWireZeroMapOldRaw K x) =
      originalWireZeroPolynomialQuotient K (originalWireZeroRawRead K x) :=
  originalWireZeroToPolynomial_reads_raw K x

#print axioms originalWireZeroPolynomialBackRaw_kills_equation
#print axioms originalWireZeroPolynomialToOld_leftInverse
#print axioms originalWireZeroPolynomialToOld_rightInverse
#print axioms originalWireZeroPolynomialEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

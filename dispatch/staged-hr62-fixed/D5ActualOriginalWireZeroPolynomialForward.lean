import D5ActualOriginalWireZeroEquation
import D5ActualOriginalWireZeroCartanPushout

/-! The algebraic equation at the old Cartan origin gives a map
from the original Wire quotient to the ordinary D5
hypersurface, with exactly the same three generators and constants. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def originalWireZeroPolynomialIdeal : Ideal (OriginalWireZeroRaw K) :=
  Ideal.span {originalWireZeroEquation K}

abbrev OriginalWireZeroPolynomialRing := OriginalWireZeroRaw K ⧸ originalWireZeroPolynomialIdeal K

def originalWireZeroPolynomialQuotient : OriginalWireZeroRaw K →+* OriginalWireZeroPolynomialRing K :=
  Ideal.Quotient.mk (originalWireZeroPolynomialIdeal K)

def originalWireZeroPolynomialFromWire :
    HROriginalWireBase.Surface K →+* OriginalWireZeroPolynomialRing K :=
  Ideal.Quotient.lift (HROriginalWireBase.EquationIdeal K)
    ((originalWireZeroPolynomialQuotient K).comp (originalWireZeroRawRead K)) (by
      have hle : HROriginalWireBase.EquationIdeal K ≤
          RingHom.ker ((originalWireZeroPolynomialQuotient K).comp (originalWireZeroRawRead K)) := by
        apply Ideal.span_le.mpr
        intro z hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        apply RingHom.mem_ker.mpr
        rw [RingHom.comp_apply, originalWireZeroRaw_reads_equation]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      exact fun _ hz => hle hz)

theorem originalCartanAtom_reads_originalWireRaw (j : Fin 5) :
    originalWireCartanAtom K j =
      Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (HROriginalWireBase.root K j)) := by
  simp [originalWireCartanAtom, originalBToSurface, originalBToSurfaceRaw, HROriginalWireBase.root]

theorem originalCartanConstant_reads_originalWireRaw (a : K) :
    originalBToSurface K (MvPolynomial.C a) =
      Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (MvPolynomial.C (MvPolynomial.C a)) := by
  simp [originalBToSurface, originalBToSurfaceRaw]

def originalWireZeroToPolynomial : OriginalWireZeroCartanRing K →+* OriginalWireZeroPolynomialRing K :=
  Ideal.Quotient.lift (originalWireZeroCartanIdeal K) (originalWireZeroPolynomialFromWire K) (by
    have hle : originalWireZeroCartanIdeal K ≤ RingHom.ker (originalWireZeroPolynomialFromWire K) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply RingHom.mem_ker.mpr
      rw [originalCartanAtom_reads_originalWireRaw]
      change originalWireZeroPolynomialQuotient K
        (originalWireZeroRawRead K (MvPolynomial.C (HROriginalWireBase.root K j))) = 0
      simp only [originalWireZeroRawRead, MvPolynomial.map_C, originalWireZeroCoeff_kills_root, map_zero]
    exact fun _ hz => hle hz)

theorem originalWireZeroToPolynomial_reads_raw (x : HROriginalWireBase.Raw K) :
    originalWireZeroToPolynomial K (originalWireZeroCartanQuotient K
      (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) x)) =
        originalWireZeroPolynomialQuotient K (originalWireZeroRawRead K x) :=
  rfl

theorem originalWireZeroToPolynomial_reads_constant (a : K) :
    originalWireZeroToPolynomial K (originalWireZeroCartanConstant K a) =
      originalWireZeroPolynomialQuotient K (MvPolynomial.C (MvPolynomial.C a)) := by
  change originalWireZeroToPolynomial K (originalWireZeroCartanQuotient K (originalBToSurface K (MvPolynomial.C a))) = _
  rw [originalCartanConstant_reads_originalWireRaw, originalWireZeroToPolynomial_reads_raw]
  simp only [originalWireZeroRawRead, MvPolynomial.map_C, originalWireZeroCoeffRead, MvPolynomial.eval₂Hom_C]

#print axioms originalCartanAtom_reads_originalWireRaw
#print axioms originalCartanConstant_reads_originalWireRaw
#print axioms originalWireZeroToPolynomial_reads_raw
#print axioms originalWireZeroToPolynomial_reads_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

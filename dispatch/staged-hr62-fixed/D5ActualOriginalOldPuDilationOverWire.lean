import D5ActualOriginalOldPuNativeDilationCartan
import D5ActualOriginalOldPuDilationWireZ
import D5ActualOriginalOldPuDilationWireXY

/-! Full Wire square of the single original old Pu chart, by extensionality
on the literal quotient and its two nested polynomial rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HROriginalWireBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldPuNativeDilation_over_Wire (i : K) (hi : i^2 = -1) (s : Kˣ) :
    (originalOldPuNativeDilation K s).toRingHom.comp (originalSixthSurfaceScalar K) =
      (originalSixthSurfaceScalar K).comp (originalWireUnitDilation i hi s).toRingHom := by
  let f := (originalOldPuNativeDilation K s).toRingHom.comp (originalSixthSurfaceScalar K)
  let g := (originalSixthSurfaceScalar K).comp (originalWireUnitDilation i hi s).toRingHom
  let q := Ideal.Quotient.mk (EquationIdeal K)
  have hB (b : OriginalParameters K) : f (originalBToSurface K b) = g (originalBToSurface K b) :=
    DFunLike.congr_fun (originalOldPuNativeDilation_reads_WireCartan K i hi s) b
  have hGround (a : K) : originalBToSurface K (MvPolynomial.C a) = q (MvPolynomial.C (MvPolynomial.C a)) := by
    change q (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))) = _
    rw [MvPolynomial.rename_C]
  have hroot (j : Fin 5) : originalBToSurface K (MvPolynomial.X j) =
      q (MvPolynomial.C (MvPolynomial.X (some j))) := by
    change q (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) = _
    rw [MvPolynomial.rename_X]
  have hCoeff : (f.comp q).comp (MvPolynomial.C : Coeff K →+* Raw K) =
      (g.comp q).comp (MvPolynomial.C : Coeff K →+* Raw K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (q (MvPolynomial.C (MvPolynomial.C a))) = g (q (MvPolynomial.C (MvPolynomial.C a)))
      rw [← hGround]
      exact hB (MvPolynomial.C a)
    · intro j
      cases j with
      | none => exact originalOldPuNativeDilation_reads_WireZ K i hi s
      | some j =>
        change f (q (MvPolynomial.C (MvPolynomial.X (some j)))) =
          g (q (MvPolynomial.C (MvPolynomial.X (some j))))
        rw [← hroot]
        exact hB (MvPolynomial.X j)
  have hRaw : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun hCoeff a
    · intro j
      cases j
      · exact originalOldPuNativeDilation_reads_WireX K i hi s
      · exact originalOldPuNativeDilation_reads_WireY K i hi s
  change f = g
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun hRaw b

#print axioms originalOldPuNativeDilation_over_Wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

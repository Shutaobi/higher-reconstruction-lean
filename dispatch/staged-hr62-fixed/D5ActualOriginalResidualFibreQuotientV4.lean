import D5ActualOriginalResidualFibreScalars
import D5ActualOriginalArcPivotPQGenerated
import D5ActualOriginalResidualFibreEquationVanishing

/-! The literal completed geometric fibre over any field-valued point
of the completed target is a quotient of the actual, nonzero fixed-Ẑ
polynomial, via the same p,q and original five ordered coefficients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalResidualOffWireReads HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalWireArcScalarSquare
open scoped TensorProduct
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (r : Fin 5) (ρ : Local.BaseRing c →+* F)

def originalResidualFibreRoot (j : Fin 5) : F :=
  ρ (morphism c (wireToAffineArc c i hi (originalWireRootMark K j)))
def originalResidualFibreZ : F :=
  ρ (morphism c (wireToAffineArc c i hi (originalWireZMark K)))

def originalResidualFibrePolynomial :
    MvPolynomial Bool F :=
  actualPivotFibreEquation (originalResidualFibreRoot c i hi ρ) r (originalResidualFibreZ c i hi ρ)

theorem originalResidualFibrePolynomial_killed :
    originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ) (originalResidualFibreFromOld c i hi r ρ)
      (originalResidualFibrePolynomial c i hi r ρ) = 0 := by
  apply originalResidualFibreEquation_killed
  · intro j
    have hr : originalPivotSurfaceScalar K r (originalWireRootMark K j) = eAtCoeff K r (MvPolynomial.X (some j)) := by
      change oldToResidual K r (residualWireRead K (originalWireRootMark K j)) = _
      rw [residualWire_root_read, oldToResidual_C]
    exact (congrArg (originalResidualFibreFromOld c i hi r ρ) hr.symm).trans
      (originalResidualFibreFromOld_reads_wire c i hi r ρ (originalWireRootMark K j))
  · exact originalResidualFibreFromOld_reads_wire c i hi r ρ (originalWireZMark K)

theorem originalResidualFibreMap_surjective :
    Function.Surjective
      (originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ) (originalResidualFibreFromOld c i hi r ρ)) := by
  let E := firstArcTensor c (originalPivotSurfaceScalar K r)
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) E := chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  let g : MvPolynomial Bool F →+* F ⊗[Surface c] E :=
    actualFibreTensorPolynomial (S := Surface c) (F := F) (originalArcPivotCoordinate K c r)
  have hg : Function.Surjective g :=
    actualFibreTensorPolynomial_surjective (S := Surface c) (F := F)
      (affineArcFromDisk c) (originalArcPivotCoordinate K c r)
      (originalArcPivotCoordinate_generated K c r i hi)
  have he :
      originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ)
        (originalResidualFibreFromOld c i hi r ρ) = g := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change MvPolynomial.eval₂Hom (originalResidualFibreScalar c i hi r ρ) _ (MvPolynomial.C x) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm
    · intro j
      have h₁ : originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ)
          (originalResidualFibreFromOld c i hi r ρ) (MvPolynomial.X j) =
          (if j then originalResidualFibreFromOld c i hi r ρ (qAt K r)
            else originalResidualFibreFromOld c i hi r ρ (pAt K r)) :=
        MvPolynomial.eval₂Hom_X' _ _ _
      have h₂ : g (MvPolynomial.X j) =
          originalResidualFibreFromArc c i hi r ρ (originalArcPivotCoordinate K c r j) :=
        MvPolynomial.eval₂Hom_X' _ _ _
      rw [h₁, h₂]
      cases j <;> rfl
  rw [he]
  exact hg

def originalResidualFibreQuotient :
    (MvPolynomial Bool F ⧸ Ideal.span ({originalResidualFibrePolynomial c i hi r ρ} : Set (MvPolynomial Bool F))) →+*
      ActualOriginalResidualFibreRing c i hi r ρ :=
  Ideal.Quotient.lift _ (originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ)
    (originalResidualFibreFromOld c i hi r ρ)) (by
      intro x hx
      have h : Ideal.span ({originalResidualFibrePolynomial c i hi r ρ} : Set (MvPolynomial Bool F)) ≤
          RingHom.ker (originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ)
            (originalResidualFibreFromOld c i hi r ρ)) :=
        by
          rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          exact originalResidualFibrePolynomial_killed c i hi r ρ
      exact RingHom.mem_ker.mp (h hx))

theorem originalResidualFibreQuotient_surjective :
    Function.Surjective (originalResidualFibreQuotient c i hi r ρ) := by
  intro z
  obtain ⟨x,hx⟩ := originalResidualFibreMap_surjective c i hi r ρ z
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  simpa only [originalResidualFibreQuotient, Ideal.Quotient.lift_mk] using hx

theorem originalResidualFibrePolynomial_nonzero :
    originalResidualFibrePolynomial c i hi r ρ ≠ 0 := by
  let f : K →+* F :=
    ρ.comp ((Ideal.Quotient.mk (Local.equation c)).comp MvPowerSeries.C)
  letI : CharZero F := ⟨by
    intro m n h
    have hh : f (m : K) = f (n : K) :=
      (map_natCast f m).trans (h.trans (map_natCast f n).symm)
    exact Nat.cast_injective (f.injective hh)⟩
  exact actualPivotFibreEquation_ne_zero _ _ _

#print axioms originalResidualFibrePolynomial_killed
#print axioms originalResidualFibreMap_surjective
#print axioms originalResidualFibreQuotient_surjective
#print axioms originalResidualFibrePolynomial_nonzero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

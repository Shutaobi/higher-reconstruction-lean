import D5GeoKMUniversalResidualDenseEquiv

/-! In each actual affine product chart of the old v-chart with the four
projective ratio lines, its polynomial coordinate reading into the pivot
and its reading into the *same* old dense graph have exactly the same
kernel. The labels of the ratio slots depend on the pivot r. No global
descent or schematic closure across completion is asserted. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [Field K]

local instance residualAmbientOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance residualAmbientOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance residualAmbientOldAct : DistribMulAction (OldVChart K) (OldVChart K) :=
  (residualAmbientOldModule K).toDistribMulAction

abbrev ResidualAmbient := MvPolynomial (Fin 4) (OldVChart K)
def ambientResidualRead (r : Fin 5) : ResidualAmbient K →+* EAt K r :=
  MvPolynomial.eval₂Hom (oldToResidual K r) (projectiveValueAt K r)
def ambientResidualActualGamma (r : Fin 5) : ResidualAmbient K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (oldVOpen K) (originalDenseRatioAt K r)

theorem ambientResidualRead_C (r : Fin 5) (a : OldVChart K) :
    ambientResidualRead K r (MvPolynomial.C a) = oldToResidual K r a := by
  simp only [ambientResidualRead, MvPolynomial.eval₂Hom_C]
theorem ambientResidualRead_X (r : Fin 5) (j : Fin 4) :
    ambientResidualRead K r (MvPolynomial.X j) = projectiveValueAt K r j := by
  simp only [ambientResidualRead, MvPolynomial.eval₂Hom_X']
private theorem ambientResidualActualGamma_C (r : Fin 5) (a : OldVChart K) :
    ambientResidualActualGamma K r (MvPolynomial.C a) = oldVOpen K a := by
  simp only [ambientResidualActualGamma, MvPolynomial.eval₂Hom_C]
private theorem ambientResidualActualGamma_X (r : Fin 5) (j : Fin 4) :
    ambientResidualActualGamma K r (MvPolynomial.X j) = originalDenseRatioAt K r j := by
  simp only [ambientResidualActualGamma, MvPolynomial.eval₂Hom_X']

variable [CharZero K]

theorem oldV_all_residual_comp (r : Fin 5) :
    (residualDenseSigma K r).comp (oldToResidual K r) = oldVOpen K := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualDenseSigma K r (oldToResidual K r (oldVCoeff K a)) = gCoeff K a
    rw [oldToResidual_C, residualDenseSigma_C]
  · intro j
    cases j
    · change residualDenseSigma K r (oldToResidual K r (oldVX K)) = gX K
      rw [oldToResidual_X, residualDenseSigma_oldX]
    · change residualDenseSigma K r (oldToResidual K r (oldVY K)) = gY K
      rw [oldToResidual_Y, residualDenseSigma_oldY]

theorem ambientResidual_dense_factorization (r : Fin 5) :
    ambientResidualActualGamma K r = (residualDenseSigma K r).comp (ambientResidualRead K r) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ambientResidualActualGamma K r (MvPolynomial.C a) =
      residualDenseSigma K r (ambientResidualRead K r (MvPolynomial.C a))
    rw [ambientResidualActualGamma_C, ambientResidualRead_C]
    exact (DFunLike.congr_fun (oldV_all_residual_comp K r) a).symm
  · intro j
    change ambientResidualActualGamma K r (MvPolynomial.X j) =
      residualDenseSigma K r (ambientResidualRead K r (MvPolynomial.X j))
    rw [ambientResidualActualGamma_X, ambientResidualRead_X, residualDenseSigma_oldRatio]

theorem ambientResidual_actual_dense_kernel (r : Fin 5) :
    RingHom.ker (ambientResidualActualGamma K r) = RingHom.ker (ambientResidualRead K r) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    apply RingHom.mem_ker.mpr
    apply residualDenseSigma_injective K r
    have h := RingHom.mem_ker.mp hz
    rw [ambientResidual_dense_factorization K r] at h
    change residualDenseSigma K r (ambientResidualRead K r z) = 0 at h
    simpa only [map_zero] using h
  · intro z hz
    apply RingHom.mem_ker.mpr
    rw [ambientResidual_dense_factorization K r]
    change residualDenseSigma K r (ambientResidualRead K r z) = 0
    rw [RingHom.mem_ker.mp hz, map_zero]

#print axioms ambientResidualRead
#print axioms ambientResidualActualGamma
#print axioms oldV_all_residual_comp
#print axioms ambientResidual_dense_factorization
#print axioms ambientResidual_actual_dense_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordDifferentialDegree21

/-! Extend the actual normalized differential to each full integer
degree by the finite clean word coordinates. The degree-one map on
the old homogeneous submodules is a restriction of the same d. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobDifferential_cleanCoefficients21 (st : StrictMinimal (susp J) u m)
    (x : NormalizedBlockAlgebra21 k u) :
    normalizedCobDifferential21 u st x =
      Finsupp.linearCombination k
        (fun w : FreeMonoid (CleanBlock21 u) =>
          normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u (FreeMonoid.toList w)))
        (normalizedCobCleanWordCoordinates21 k u x) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let D := normalizedCobDifferential21 u st
  let F : FreeMonoid (CleanBlock21 u) → NormalizedBlockAlgebra21 k u :=
    fun w => D (normalizedCobCleanWord21 k u (FreeMonoid.toList w))
  have h : D.comp E.symm.toLinearEquiv.toLinearMap = Finsupp.linearCombination k F := by
    apply Finsupp.lhom_ext
    intro w a
    have e : (Finsupp.single w a : Words k (CleanBlock21 u)) =
        a • word (FreeMonoid.toList w) := by
      change MonoidAlgebra.single w a = a • MonoidAlgebra.single w (1:k)
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    have hw : E.symm (word (FreeMonoid.toList w)) = normalizedCobCleanWord21 k u (FreeMonoid.toList w) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 (k:=k) u (FreeMonoid.toList w)).symm
    change D (E.symm (Finsupp.single w a)) = Finsupp.linearCombination k F (Finsupp.single w a)
    rw [Finsupp.linearCombination_single,e,map_smul,map_smul,hw]
  have hh := LinearMap.congr_fun h (E x)
  change D (E.symm (E x)) = _ at hh
  rw [AlgEquiv.symm_apply_apply] at hh
  exact hh

theorem normalizedCobDifferential_integral21 (st : StrictMinimal (susp J) u m)
    {n : ℤ} {x : NormalizedBlockAlgebra21 k u} (hx : x ∈ normalizedCobIntegralPiece21 k u n) :
    normalizedCobDifferential21 u st x ∈ normalizedCobIntegralPiece21 k u (n+1) := by
  rw [normalizedCobDifferential_cleanCoefficients21]
  apply combination_mem
  intro w hw
  have h := (mem_normalizedCobIntegralPiece21 u n x).mp hx w hw
  rw [← h]
  exact normalizedCobDifferential_cleanWordIntegral21 u st (FreeMonoid.toList w)

def normalizedCobGradedDifferential21 (st : StrictMinimal (susp J) u m) (n : ℤ) :
    ↥(normalizedCobIntegralPiece21 k u n) →ₗ[k] ↥(normalizedCobIntegralPiece21 k u (n+1)) :=
  ((normalizedCobDifferential21 u st).comp (normalizedCobIntegralPiece21 k u n).subtype).codRestrict
    (normalizedCobIntegralPiece21 k u (n+1)) (fun y => normalizedCobDifferential_integral21 u st y.property)

theorem normalizedCobGradedDifferential_read21 (st : StrictMinimal (susp J) u m) (n : ℤ)
    (x : normalizedCobIntegralPiece21 k u n) :
    (normalizedCobGradedDifferential21 u st n x).val = normalizedCobDifferential21 u st x.val :=
  rfl

#print axioms normalizedCobDifferential_cleanCoefficients21
#print axioms normalizedCobDifferential_integral21
#print axioms normalizedCobGradedDifferential21
#print axioms normalizedCobGradedDifferential_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

import D5ActualOriginalSixOldWireResidueFibreCartesian
import D5ActualOriginalOldWireBoolFibreDimensionOfKrullBound

/-! A dimension bound on the actual categorical residue fibre of the
literal six-chart projection. The old fibre is used over the same Wire
point, with its already-verified Cartesian legs. No reduced fibre or
base-changed coefficient sheaf is substituted. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalKMNamedSixFaithfulTarget HROriginalKMOpenCoverDimension
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

/-- The categorical pullback of the literal six-chart map and the actual
residue point, with its specified instance from the verified Cartesian cone. -/
def originalSixWireResiduePullback : Scheme.{u} := by
  letI : HasPullback (originalSixWireProjection K)
      (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x))) :=
    (originalSixWireResidueFibre_isPullback K x).hasPullback
  exact pullback (originalSixWireProjection K) (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x)))

/-- Comparison from the actual old fibre, for the very same chosen pullback. -/
def originalSixWireResiduePullbackIso :
    independentOldWireResidueFibre K x ≅ originalSixWireResiduePullback K x := by
  letI : HasPullback (originalSixWireProjection K)
      (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x))) :=
    (originalSixWireResidueFibre_isPullback K x).hasPullback
  exact (originalSixWireResidueFibre_isPullback K x).isoPullback

theorem originalSixWireResidueFibre_noTwo_of_boolKrullDim
    (hF : Order.krullDim (PrimeSpectrum (MvPolynomial Bool (OriginalOldWireResidueField x))) ≤
      ((2 : ℕ) : WithBot ℕ∞)) :
    NoTwoStrictSpecializations (originalSixWireResiduePullback K x) := by
  let e := originalSixWireResiduePullbackIso K x
  have h := independentOldWireResidueFibre_noTwo K x
    (actualPolynomialFibreDimensionTwo_of_boolKrullDim (OriginalOldWireResidueField x) hF)
  letI : IsOpenImmersion e.inv := inferInstance
  have hh := e.inv.isOpenEmbedding
  intro a b c hab hbc neab nebc
  apply h (e.inv.base a) (e.inv.base b) (e.inv.base c)
  · apply specializes_iff_forall_open.mpr
    intro V hV hb
    exact hab.mem_open (hh.continuous.isOpen_preimage V hV) hb
  · apply specializes_iff_forall_open.mpr
    intro V hV hc
    exact hbc.mem_open (hh.continuous.isOpen_preimage V hV) hc
  · exact fun eq => neab (hh.injective eq)
  · exact fun eq => nebc (hh.injective eq)

#print axioms originalSixWireResiduePullback
#print axioms originalSixWireResiduePullbackIso
#print axioms originalSixWireResidueFibre_noTwo_of_boolKrullDim
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

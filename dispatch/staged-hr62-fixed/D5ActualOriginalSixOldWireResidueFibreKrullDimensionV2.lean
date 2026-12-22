import D5ActualOriginalSixOldWireResidueFibreDimension
import D5ActualIndependentOldWireResidueFibreSober
import Mathlib.Topology.KrullDimension

/-! Read the actual residue-fibre specialization bound as a numerical
Krull bound. Sobriety of the same scheme turns any increasing chain
of irreducible closed subsets into a reversed chain of generic points. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMNamedSixFaithfulTarget
open HROriginalKMOpenCoverDimension
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

theorem originalSixWireResidueFibre_krullDim_le_one
    (hF : Order.krullDim (PrimeSpectrum (MvPolynomial Bool (OriginalOldWireResidueField x))) ≤
      ((2 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (pullback (originalSixWireProjection K)
      (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x)))) ≤ 1 := by
  let X : Scheme.{u} := pullback (originalSixWireProjection K)
    (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x)))
  let e : independentOldWireResidueFibre K x ≅ X :=
    (originalSixWireResidueFibre_isPullback K x).isoPullback
  letI : QuasiSober (independentOldWireResidueFibre K x) :=
    independentOldWireResidueFibre_quasiSober K x
  letI : IsOpenImmersion e.inv := inferInstance
  letI : QuasiSober X := e.inv.isOpenEmbedding.quasiSober
  have hb : NoTwoStrictSpecializations X := originalSixWireResidueFibre_noTwo_of_boolKrullDim K x hF
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds X) ≤ 1
  apply Order.krullDim_le_one_iff.mpr
  intro D
  classical
  by_cases minD : IsMin D
  · exact Or.inl minD
  · right
    apply isMax_iff_forall_not_lt.mpr
    intro E hDE
    have below : ∃ C : TopologicalSpace.IrreducibleCloseds X, C < D := by
      by_contra h
      exact minD (isMin_iff_forall_not_lt.mpr (fun C hCD => h ⟨C,hCD⟩))
    obtain ⟨C, hCD⟩ := below
    obtain ⟨e, he⟩ := QuasiSober.sober E.is_irreducible' E.is_closed'
    obtain ⟨d, hd⟩ := QuasiSober.sober D.is_irreducible' D.is_closed'
    obtain ⟨c, hc⟩ := QuasiSober.sober C.is_irreducible' C.is_closed'
    have hdE : d ∈ (E : Set X) := hDE.le hd.mem
    have hcD : c ∈ (D : Set X) := hCD.le hc.mem
    apply hb e d c (he.specializes hdE) (hd.specializes hcD)
    · intro eq
      apply hDE.ne
      apply TopologicalSpace.IrreducibleCloseds.ext
      exact hd.def.symm.trans ((congrArg (fun z : X => closure ({z} : Set X)) eq.symm).trans he.def)
    · intro eq
      apply hCD.ne
      apply TopologicalSpace.IrreducibleCloseds.ext
      exact hc.def.symm.trans ((congrArg (fun z : X => closure ({z} : Set X)) eq.symm).trans hd.def)

#print axioms originalSixWireResidueFibre_krullDim_le_one
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end

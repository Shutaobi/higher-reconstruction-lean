import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralImage21
import HigherReconstruction.HHBarMap

/-! Exhaustivity of the actual relative degree images, independently of
their directness. Every element of the original RingQuot comes from a finite
raw word combination, using its exact existing word coordinates and μ. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalWordSum21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalBlockMk21 S K x =
      Finsupp.linearCombination K
        (fun w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S)) =>
          relativeNormalBlockMk21 S K (rawCobBlockWord21 K (FreeMonoid.toList w)))
        (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x) := by
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  let μ := relativeNormalBlockMk21 S K
  let F : Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S)) →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
    μ.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap
  let f (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :=
    μ (rawCobBlockWord21 K (FreeMonoid.toList w))
  have h : F = Finsupp.linearCombination K f := by
    apply HHBarMap.ext_word
    intro w
    have he : e.symm (word w) = rawCobBlockWord21 K w := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (rawCobWordCoordinates_word21 (k:=K) w).symm
    calc
      F (word w) = μ (rawCobBlockWord21 K w) := congrArg μ he
      _ = (1 : K) • f (FreeMonoid.ofList w) := (one_smul K _).symm
      _ = Finsupp.linearCombination K f (word w) :=
        (Finsupp.linearCombination_single (v:=f) K 1 (FreeMonoid.ofList w)).symm
  have hr := LinearMap.congr_fun h (e x)
  change μ (e.symm (e x)) = _ at hr
  rw [AlgEquiv.symm_apply_apply] at hr
  exact hr

theorem relativeNormalIntegralImage_word21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) ∈
      relativeNormalIntegralImage21 S K (rawCobBlockWeight21 bs) :=
  relativeNormalIntegralImage_mk21 S K (rawCobIntegralPiece_word21 (k:=K) bs)

theorem relativeNormalIntegralImage_exhausts21 :
    (⨆ n : ℤ, relativeNormalIntegralImage21 S K n) = ⊤ := by
  apply top_unique
  intro z _
  have hsurj : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  obtain ⟨x,rfl⟩ := hsurj z
  rw [relativeNormalWordSum21 S K x]
  apply BarTriangular.combination_mem
  intro w _
  exact (le_iSup (relativeNormalIntegralImage21 S K) (rawCobBlockWeight21 (FreeMonoid.toList w)))
    (relativeNormalIntegralImage_word21 S K (FreeMonoid.toList w))

#print axioms relativeNormalWordSum21
#print axioms relativeNormalIntegralImage_word21
#print axioms relativeNormalIntegralImage_exhausts21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

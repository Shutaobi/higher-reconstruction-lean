import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalPositiveWordSpan21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalScalarAugmentation21

/-! The actual scalar augmentation is the empty-word coordinate before
passing through the original μ. Its kernel in that same quotient is the
ordinary finite nonempty-word span. No category or dg comparison follows. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalScalarAug_emptyCoeff21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K x) =
      rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x 1 := by
  let f (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :=
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K (FreeMonoid.toList w))
  have h : (relativeNormalScalarAug21 S K).toLinearMap.comp (Finsupp.linearCombination K f) =
      Finsupp.lapply (1 : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) := by
    apply HHBarMap.ext_word
    intro bs
    change relativeNormalScalarAug21 S K
        (Finsupp.linearCombination K f (Finsupp.single (FreeMonoid.ofList bs) 1)) =
      (Finsupp.single (FreeMonoid.ofList bs) (1 : K)) 1
    rw [Finsupp.linearCombination_single, one_smul]
    change relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs)) = _
    cases bs with
    | nil =>
        change relativeNormalScalarAug21 S K (relativeNormalBlockMk21 S K 1) =
          (Finsupp.single (1 : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (1 : K)) 1
        rw [map_one, map_one, Finsupp.single_eq_same]
    | cons b bs =>
        have hn : FreeMonoid.ofList (b :: bs) ≠ 1 := by
          intro e
          have e' := congrArg FreeMonoid.toList e
          exact List.cons_ne_nil b bs e'
        have hz :
            relativeNormalScalarAug21 S K
              (relativeNormalBlockMk21 S K (rawCobBlockWord21 K (b :: bs))) = 0 :=
          relativeNormalScalarAug_nonemptyWord21 S K (List.cons_ne_nil b bs)
        rw [hz]
        exact (Finsupp.single_eq_of_ne (by first | exact hn | exact hn.symm)).symm
  rw [relativeNormalWordSum21 S K x]
  exact LinearMap.congr_fun h (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x)

theorem relativeNormalScalarAug_zero_memPositive21 (y : RelativeNormalBlockAlgebra21 S K)
    (hy : relativeNormalScalarAug21 S K y = 0) :
    y ∈ relativeNormalPositiveWordSpan21 S K := by
  have h : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  obtain ⟨x,rfl⟩ := h y
  exact relativeNormalWordSum_memPositive21 S K x ((relativeNormalScalarAug_emptyCoeff21 S K x).symm.trans hy)

theorem relativeNormalScalarAug_ker_eq_positive21 :
    LinearMap.ker (relativeNormalScalarAug21 S K).toLinearMap = relativeNormalPositiveWordSpan21 S K := by
  apply le_antisymm
  · intro y hy
    exact relativeNormalScalarAug_zero_memPositive21 S K y (LinearMap.mem_ker.mp hy)
  · unfold relativeNormalPositiveWordSpan21
    apply Submodule.span_le.mpr
    rintro _ ⟨bs,hb,rfl⟩
    exact LinearMap.mem_ker.mpr (relativeNormalScalarAug_nonemptyWord21 S K hb)

#print axioms relativeNormalScalarAug_emptyCoeff21
#print axioms relativeNormalScalarAug_zero_memPositive21
#print axioms relativeNormalScalarAug_ker_eq_positive21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

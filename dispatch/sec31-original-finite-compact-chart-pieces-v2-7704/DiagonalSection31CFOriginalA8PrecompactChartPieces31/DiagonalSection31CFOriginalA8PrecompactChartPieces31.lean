import HigherReconstruction.DiagonalSection31CFOriginalA8CompactChartApplication31
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! On the actual first-aerial chart, disjointify the finite precompact
restrictions of the original oriented atlas without changing their maps.
This constructs the measurable pieces and their local integrability
from compactly bounded chart coefficients. It does not posit a compact
configuration space or an equality of integrals. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped Classical

variable {b n : ℕ}

private def cf31FirstChartCell {ι : Type*} [LinearOrder ι]
    (B : ι → Set (Chart ℝ b n)) (i : ι) : Set (Chart ℝ b n) :=
  B i \ ⋃ j ∈ {j : ι | j < i}, B j

private theorem cf31FirstChartCell_measurable {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : ι → Set (Chart ℝ b n)) (hB : ∀ i, MeasurableSet (B i)) (i : ι) :
    MeasurableSet (cf31FirstChartCell B i) := by
  unfold cf31FirstChartCell
  exact (hB i).diff (MeasurableSet.biUnion ((Set.toFinite {j : ι | j < i}).countable)
    (fun j _ => hB j))

private theorem cf31FirstChartCell_iUnion {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : ι → Set (Chart ℝ b n)) :
    (⋃ i, cf31FirstChartCell B i) = ⋃ i, B i := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hi.1⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨j, hj⟩
    let V : Finset ι := Finset.univ.filter (fun i => x ∈ B i)
    have inV (i : ι) : i ∈ V ↔ x ∈ B i := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    have hV : V.Nonempty := ⟨j, (inV j).2 hj⟩
    let i := V.min' hV
    refine Set.mem_iUnion.2 ⟨i, (inV i).1 (V.min'_mem hV), ?_⟩
    intro h
    rcases Set.mem_iUnion.1 h with ⟨k, hk⟩
    rcases Set.mem_iUnion.1 hk with ⟨hki, hk⟩
    exact (not_lt_of_ge (V.min'_le k ((inV k).2 hk))) hki

private theorem cf31FirstChartCell_disjoint {ι : Type*} [LinearOrder ι]
    (B : ι → Set (Chart ℝ b n)) :
    Pairwise (fun i j => Disjoint (cf31FirstChartCell B i) (cf31FirstChartCell B j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨h, hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨h, hj.1⟩⟩)

/-- No disjointness or integrability is assumed. The atlas coordinate
sets U are open on the interior and lie in compact coordinate sets K
where the very same coefficient is continuous. -/
theorem cf31OriginalA8_disjointPrecompactChartPieces31
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (U K : ι → Set (Chart ℝ b n))
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : ι → Chart ℝ b n → ℝ)
    (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i))
    (hUK : ∀ i, U i ⊆ K i)
    (hac : ∀ i, ContinuousOn (a i) (K i))
    (hf : ∀ i, Set.InjOn (f i) (U i))
    (hd : ∀ i y, y ∈ U i → HasFDerivAt (f i) (F i y) y)
    (hUcover : (⋃ i, f i '' U i) = actualRealChartDomain31 b n) :
    ∃ s : ι → Set (Chart ℝ b n),
      (∀ i, s i ⊆ U i) ∧
      (∀ i, MeasurableSet (s i)) ∧
      (∀ i, IntegrableOn (a i) (s i) (actualRealSlotVolume31 b n)) ∧
      (⋃ i, f i '' s i) = actualRealChartDomain31 b n ∧
      Pairwise (fun i j => Disjoint (f i '' s i) (f j '' s j)) := by
  let B : ι → Set (Chart ℝ b n) := fun i => f i '' U i
  let T : ι → Set (Chart ℝ b n) := cf31FirstChartCell B
  let s : ι → Set (Chart ℝ b n) := fun i => U i ∩ (f i) ⁻¹' T i
  have hBs (i : ι) : MeasurableSet (B i) :=
    measurable_image_of_fderivWithin (hU i).measurableSet
      (fun y hy => (hd i y hy).hasFDerivWithinAt) (hf i)
  have hTs (i : ι) : MeasurableSet (T i) := cf31FirstChartCell_measurable B hBs i
  have hsub (i : ι) : s i ⊆ U i := fun _ hy => hy.1
  have hcont (i : ι) : ContinuousOn (f i) (U i) :=
    fun y hy => (hd i y hy).continuousAt.continuousWithinAt
  have hs (i : ι) : MeasurableSet (s i) := by
    let g : U i → Chart ℝ b n := fun y => f i y.val
    have hg : Measurable g := (hcont i).restrict.measurable
    have h := (MeasurableEmbedding.subtype_coe (hU i).measurableSet).measurableSet_image.2
      ((hTs i).preimage hg)
    have hEq : (Subtype.val : U i → Chart ℝ b n) '' (g ⁻¹' T i) = s i := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · intro hy
        exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
    exact hEq ▸ h
  have him (i : ι) : f i '' s i = T i := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · intro hz
      obtain ⟨y, hy, e⟩ := hz.1
      have hyT : f i y ∈ T i := by
        rw [e]
        exact hz
      exact ⟨y, ⟨hy, hyT⟩, e⟩
  have hL (i : ι) : IntegrableOn (a i) (s i) (actualRealSlotVolume31 b n) := by
    change IntegrableOn (a i) (s i) (volume : MeasureTheory.Measure (Slot b n → ℝ))
    exact ((hac i).integrableOn_compact (hK i)).mono_set ((hsub i).trans (hUK i))
  refine ⟨s, hsub, hs, hL, ?_, ?_⟩
  · rw [funext him]
    exact (cf31FirstChartCell_iUnion B).trans hUcover
  · intro i j hij
    rw [him i, him j]
    exact cf31FirstChartCell_disjoint B hij

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_disjointPrecompactChartPieces31

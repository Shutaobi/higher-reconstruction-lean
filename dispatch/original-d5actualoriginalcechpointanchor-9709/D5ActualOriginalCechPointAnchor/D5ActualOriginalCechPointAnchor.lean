import D5ActualOriginalCechStacksTupleAffine

/-! A pointwise anchor in the literal original Fin 6 cover.
Unlike the sectionwise local contraction, the anchor here varies
with the point. Prepending it preserves membership in the true
tuple open, even when its index already occurs in the tuple. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTupleOpen_mem_iff {n : ℕ} (t : Fin (n+1) → Fin 6)
    (x : literalSixChartScheme K) :
    x ∈ nativeD5OriginalCechTupleOpen K t ↔ ∀ j, x ∈ nativeD5OriginalSixOrderedAtlas K (t j) := by
  change x ∈ Finset.univ.inf ((nativeD5OriginalSixOrderedAtlas K) ∘ t) ↔ _
  constructor
  · intro hx j
    have h : Finset.univ.inf ((nativeD5OriginalSixOrderedAtlas K) ∘ t) ≤
        nativeD5OriginalSixOrderedAtlas K (t j) :=
      Finset.inf_le (Finset.mem_univ j)
    exact h hx
  · intro h
    exact Finset.inf_induction
      (p := fun W : (literalSixChartScheme K).Opens => x ∈ W)
      True.intro (fun _ hu _ hv => ⟨hu, hv⟩) (fun j _ => h j)

theorem nativeD5OriginalCechPointAnchor_exists (x : literalSixChartScheme K) :
    ∃ a : Fin 6, x ∈ nativeD5OriginalSixOrderedAtlas K a := by
  apply Opens.mem_iSup.mp
  rw [nativeD5OriginalSixOrderedAtlas_cover K]
  exact True.intro

def nativeD5OriginalCechPointAnchor (x : literalSixChartScheme K) : Fin 6 :=
  Classical.choose (nativeD5OriginalCechPointAnchor_exists K x)

theorem nativeD5OriginalCechPointAnchor_mem (x : literalSixChartScheme K) :
    x ∈ nativeD5OriginalSixOrderedAtlas K (nativeD5OriginalCechPointAnchor K x) :=
  Classical.choose_spec (nativeD5OriginalCechPointAnchor_exists K x)

theorem nativeD5OriginalCechPointAnchor_prepend_mem {n : ℕ} (t : Fin (n+1) → Fin 6)
    (x : literalSixChartScheme K) (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    x ∈ nativeD5OriginalCechTupleOpen K (Fin.cons (nativeD5OriginalCechPointAnchor K x) t) := by
  apply (nativeD5OriginalCechTupleOpen_mem_iff K _ x).mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.cons_zero] using nativeD5OriginalCechPointAnchor_mem K x
  · simpa only [Fin.cons_succ] using (nativeD5OriginalCechTupleOpen_mem_iff K t x).mp hx i

#print axioms nativeD5OriginalCechTupleOpen_mem_iff
#print axioms nativeD5OriginalCechPointAnchor_exists
#print axioms nativeD5OriginalCechPointAnchor
#print axioms nativeD5OriginalCechPointAnchor_mem
#print axioms nativeD5OriginalCechPointAnchor_prepend_mem
end HigherReconstruction.D5ActualAffine
end

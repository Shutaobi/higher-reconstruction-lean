import D5ActualSpecBasicEndGluedValue
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! A genuine chart immersion transports the actual principal basis
to original subopens of X, not to a replacement sheaf on a range
known only up to a topological point test. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

abbrev nativeActualChartBasicOpen (j : Spec A ⟶ X) [IsOpenImmersion j] (a : A) : X.Opens :=
  j ''ᵁ (PrimeSpectrum.basicOpen a)

theorem nativeActualChartBasicOpen_le (j : Spec A ⟶ X) [IsOpenImmersion j] (a : A) :
    nativeActualChartBasicOpen j a ≤ j.opensRange :=
  (j.image_le_image_of_le (show (PrimeSpectrum.basicOpen a : (Spec A).Opens) ≤ ⊤ from le_top)).trans
    (le_of_eq j.image_top_eq_opensRange)

theorem nativeActualChartBasicOpen_preimage (j : Spec A ⟶ X) [IsOpenImmersion j] (a : A) :
    j ⁻¹ᵁ (nativeActualChartBasicOpen j a) = PrimeSpectrum.basicOpen a :=
  j.preimage_image_eq _

def nativeActualChartBasicBelow (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) :=
  {a : A // nativeActualChartBasicOpen j a ≤ W}

theorem nativeActualChart_coverByBasicBelow (j : Spec A ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hw : W ≤ j.opensRange) :
    W ≤ ⨆ i : nativeActualChartBasicBelow j W, nativeActualChartBasicOpen j i.val := by
  intro x hx
  have hr : x ∈ Set.range j.base := hw hx
  obtain ⟨y, rfl⟩ := hr
  have hy : y ∈ j ⁻¹ᵁ W := hx
  have inCover := nativeSpec_cover_by_basicBelow A (j ⁻¹ᵁ W) hy
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp inCover
  have hV : nativeActualChartBasicOpen j a.val ≤ W :=
    (j.image_le_image_of_le a.property).trans
      ((le_of_eq (j.image_preimage_eq_opensRange_inter W)).trans inf_le_right)
  let i : nativeActualChartBasicBelow j W := ⟨a.val, hV⟩
  exact (le_iSup (fun q : nativeActualChartBasicBelow j W => nativeActualChartBasicOpen j q.val) i)
    (show j.base y ∈ nativeActualChartBasicOpen j i.val from ⟨y, ha, rfl⟩)

theorem nativeActualSection_eq_of_chartBasicReads (j : Spec A ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hw : W ≤ j.opensRange) (T : X.Modules) (x y : chartSections W T)
    (reads : ∀ i : nativeActualChartBasicBelow j W,
      T.val.map (homOfLE i.property).op x = T.val.map (homOfLE i.property).op y) : x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i : nativeActualChartBasicBelow j W => nativeActualChartBasicOpen j i.val)
    W (fun i => homOfLE i.property) (nativeActualChart_coverByBasicBelow j W hw) x y reads

#print axioms nativeActualChartBasicOpen_le
#print axioms nativeActualChartBasicOpen_preimage
#print axioms nativeActualChart_coverByBasicBelow
#print axioms nativeActualSection_eq_of_chartBasicReads
end HigherReconstruction.D5ActualAffine
end

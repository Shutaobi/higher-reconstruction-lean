import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! Add after the genuine colored quotient presentation in the same module.
All original insertion sites disjoint from the selected marked occurrence
remain in the true local ideal, even if m itself outputs a fresh unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- The actual χ(prefix)*m(V)_a summand after compression in the original
nonempty insertionSites list. The two outside contexts are arbitrary
compatible macro paths; the same surviving mark is kept in this block. -/
theorem actual_disjoint_insertion_mem_unitSpan21 (W : Objectwise H g u m)
    {x i l y j : O} (P : Macro H x i) (T : Macro H l y)
    {w L V R : List A} (hw : H.Path i l w) (site : (L,V,R) ∈ insertionSites w)
    (mark : u j ∈ L ∨ u j ∈ R) (a : A) (ha : a ∈ (m V).support) :
    ∃ hp : H.Path i l (L ++ a :: R), ∃ hn : L ++ a :: R ≠ [],
      Finsupp.single (paste (paste P (block (L ++ a :: R) hp hn)) T)
        (koszulSign k (degree g L) * m V a) ∈ unitSpan W x y := by
  have eq := (mem_insertionSites.mp site).1
  have all : H.Path i l (L ++ (V ++ R)) := by
    rw [← eq] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨s,hL,hVR⟩ := cut all
  obtain ⟨t,hV,hR⟩ := cut hVR
  obtain ⟨hs,ht⟩ := W.typed hV a ha
  have hp : H.Path i l (L ++ a :: R) := path_join hL (.cons hs ht hR)
  have hn : L ++ a :: R ≠ [] := by simp
  have hit : u j ∈ L ++ a :: R :=
    List.mem_append.mpr (mark.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)))
  have long : 2 ≤ (L ++ a :: R).length := by
    cases L with
    | nil =>
      cases R with
      | nil => simp at mark
      | cons b r => simp
    | cons b s =>
      simp only [List.length_append,List.length_cons]
      omega
  refine ⟨hp,hn,?_⟩
  let q := paste (paste P (block (L ++ a :: R) hp hn)) T
  have one : Finsupp.single q (1 : k) ∈ unitSpan W x y :=
    Submodule.subset_span (Rel.marked (W:=W) i l P T (L ++ a :: R) hp hn long j hit)
  have z := (unitSpan W x y).smul_mem (koszulSign k (degree g L) * m V a) one
  rw [Finsupp.smul_single'] at z
  change Finsupp.single q ((koszulSign k (degree g L) * m V a) * 1) ∈ unitSpan W x y at z
  simpa only [mul_one] using z

#print axioms actual_disjoint_insertion_mem_unitSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

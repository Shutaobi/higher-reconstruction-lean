import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! The only nonzero insertion that can cover two marked positions with
no marked letter outside the middle is binary. In a long input this term
is already in the specified colored span, by itself. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem adjacent_local_marks21 (W : Objectwise H g u m) {s t i l : O}
    (path : H.Path i l [u s,u t]) :
    s=t ∧ m [u s,u t] = Finsupp.single (u t) (-1:k) := by
  cases path with
  | cons _ h₁ rest =>
    cases rest with
    | cons h₂ _ _ =>
      have hst : s=t := (W.unit_tgt s).symm.trans (h₁.trans (h₂.symm.trans (W.unit_src t)))
      refine ⟨hst,?_⟩
      rw [hst]
      simpa only [W.unit_src] using W.lunit (u t)

/-- Not counted twice, even if the two letters have the same spelling. -/
theorem actual_two_mark_binary_mem_unitSpan21 (W : Objectwise H g u m)
    {x i l y s t : O} (P : Macro H x i) (T : Macro H l y) {w L R : List A}
    (hw : H.Path i l w) (big : 3 ≤ w.length)
    (site : (L,[u s,u t],R) ∈ insertionSites w)
    (a : A) (ha : a ∈ (m [u s,u t]).support) :
    s = t ∧ a = u t ∧ ∃ hp : H.Path i l (L++a::R), ∃ hn : L++a::R ≠ [],
      Finsupp.single (paste (paste P (block (L++a::R) hp hn)) T)
        (koszulSign k (degree g L)*m [u s,u t] a) ∈ unitSpan W x y := by
  classical
  have eq := (mem_insertionSites.mp site).1
  have all : H.Path i l (L ++ ([u s,u t] ++ R)) := by
    rw [←eq] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨b,p,p'⟩ := cut all
  obtain ⟨c,q,r⟩ := cut p'
  obtain ⟨hst,row⟩ := adjacent_local_marks21 W q
  have hu : a = u t := by
    by_contra h
    have nz := Finsupp.mem_support_iff.mp ha
    apply nz
    rw [row]
    first | exact Finsupp.single_eq_of_ne (Ne.symm h) | exact Finsupp.single_eq_of_ne h
  obtain ⟨hs,ht⟩ := W.typed q a ha
  have path : H.Path i l (L++a::R) := path_join p (.cons hs ht r)
  have ne : L++a::R ≠ [] := by simp
  have le : 2 ≤ (L++a::R).length := by
    have he := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at he ⊢
    omega
  have hit : u t ∈ L++a::R :=
    List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl hu.symm)))
  let z := paste (paste P (block (L++a::R) path ne)) T
  have one : Finsupp.single z (1:k) ∈ unitSpan W x y :=
    Submodule.subset_span (Rel.marked (W:=W) i l P T (L++a::R) path ne le t hit)
  refine ⟨hst,hu,path,ne,?_⟩
  have scaled := (unitSpan W x y).smul_mem (koszulSign k (degree g L)*m [u s,u t] a) one
  rw [Finsupp.smul_single'] at scaled
  change Finsupp.single z ((koszulSign k (degree g L)*m [u s,u t] a)*1) ∈ unitSpan W x y at scaled
  simpa only [mul_one] using scaled

#print axioms actual_two_mark_binary_mem_unitSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
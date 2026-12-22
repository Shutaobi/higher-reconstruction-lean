import HigherReconstruction.DiagonalShiftRowsSelectedLHActualFeedCoreRead21

/-! Exact replacement of the actual transfer cores by the frozen typed
feeds along original true paths. Every enumerated nonempty block/site
is cut from the same composable word. No equality on an arbitrary
broken word is needed or asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

section TrueWord
variable {k A B O : Type} [Field k]

private theorem selectedLHActualTaylorPathCongr21 (H : Incidence A O)
    {f f' : List A → Letters k B}
    (agree : ∀ {i j w}, H.Path i j w → w ≠ [] → f w = f' w)
    {i j : O} {x : Words k A} (hx : x ∈ Supported k (H.Path i j)) :
    taylor f x = taylor f' x := by
  let e := taylor f - taylor f'
  have z : e x = 0 := by
    apply BarVariation.linear_kill e _ hx
    intro w p
    change taylor f (word w) - taylor f' (word w) = 0
    cases w with
    | nil => rw [taylor_word, taylor_word, sub_self]
    | cons a w =>
        rw [taylor_word, taylor_word]
        change f (a::w) - f' (a::w) = 0
        exact sub_eq_zero.mpr (agree p (List.cons_ne_nil _ _))
  exact sub_eq_zero.mp z

private theorem selectedLHActualCutProductCongr21 (H : Incidence A O)
    {f f' : List A → Letters k B}
    (agree : ∀ {i j w}, H.Path i j w → w ≠ [] → f w = f' w)
    (parts : List (List A)) (i j : O) (p : H.Path i j parts.flatten)
    (ne : ∀ b ∈ parts, b ≠ []) :
    (parts.map (letter ∘ f)).prod = (parts.map (letter ∘ f')).prod := by
  induction parts generalizing i j with
  | nil => rfl
  | cons b bs ih =>
      have p' : H.Path i j (b++bs.flatten) := p
      obtain ⟨a,pb,ps⟩ := Composable.cut p'
      simp only [List.map_cons, List.prod_cons, Function.comp_apply]
      rw [agree pb (ne b List.mem_cons_self), ih a j ps (fun t ht => ne t (List.mem_cons_of_mem _ ht))]

private theorem selectedLHActualExpandPathCongr21 (H : Incidence A O)
    {f f' : List A → Letters k B}
    (agree : ∀ {i j w}, H.Path i j w → w ≠ [] → f w = f' w)
    {i j : O} {w : List A} (p : H.Path i j w) :
    expand f (word w) = expand f' (word w) := by
  rw [expand_word, expand_word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  obtain ⟨e,ne⟩ := cut_blocks hs
  exact selectedLHActualCutProductCongr21 H agree s i j (e.symm ▸ p) ne

private theorem selectedLHActualInsertPathCongr21 (H : Incidence A O) (wt : A → ℤ)
    {m m' : List A → Letters k A}
    (agree : ∀ {i j w}, H.Path i j w → w ≠ [] → m w = m' w)
    {i j : O} {w : List A} (p : H.Path i j w) :
    insertionBar wt m (word w) = insertionBar wt m' (word w) := by
  rw [insertionBar_word, insertionBar_word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,u,r⟩ hs
  obtain ⟨e,ne⟩ := mem_insertionSites.mp hs
  have p' : H.Path i j (l++(u++r)) := by
    rw [← List.append_assoc]
    exact e.symm ▸ p
  obtain ⟨a,_,t⟩ := Composable.cut (p:=l) (q:=u++r) p'
  obtain ⟨_,q,_⟩ := Composable.cut (p:=u) (q:=r) t
  change koszulSign k (degree wt l) • (word l * letter (m u) * word r) =
    koszulSign k (degree wt l) • (word l * letter (m' u) * word r)
  rw [agree q ne]

end TrueWord

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualProjectFeed_taylorOnSupport21 {i j : Slot.{0}}
    {x : Words k (Letter S)} (hx : x ∈ Supported k ((inc S).Path i j)) :
    taylor (transferRows S (selectedLHActualProjectFeed21 S C)) x =
      taylor (selectedLHProjectionTaylor21 S C) x :=
  selectedLHActualTaylorPathCongr21 (inc S)
    (fun p ne => selectedLHActualProjectFeed_coreOn21 S C p ne) hx

theorem selectedLHActualOperationFeed_negTaylorOnSupport21 {i j : Slot.{0}}
    {x : Words k S.labels.Label} (hx : x ∈ Supported k (S.matrixIncidence.Path i j)) :
    taylor (-(operation S (selectedLHActualOperationFeed21 S C))) x =
      taylor (-(selectedLHOperationTaylor21 S C)) x :=
  selectedLHActualTaylorPathCongr21 S.matrixIncidence
    (fun p ne => congrArg (fun y : Letters k S.labels.Label => -y)
      (selectedLHActualOperationFeed_coreOn21 S C p ne)) hx

theorem selectedLHActualProjectFeed_expandOn21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    expand (transferRows S (selectedLHActualProjectFeed21 S C)) (word w) =
      expand (selectedLHProjectionTaylor21 S C) (word w) :=
  selectedLHActualExpandPathCongr21 (inc S)
    (fun hp ne => selectedLHActualProjectFeed_coreOn21 S C hp ne) p

theorem selectedLHActualOperationFeed_negInsertOn21 {i j : Slot.{0}} {w : List S.labels.Label}
    (p : S.matrixIncidence.Path i j w) :
    insertionBar S.labels.degree (-(operation S (selectedLHActualOperationFeed21 S C))) (word w) =
      insertionBar S.labels.degree (-(selectedLHOperationTaylor21 S C)) (word w) :=
  selectedLHActualInsertPathCongr21 S.matrixIncidence S.labels.degree
    (fun hp ne => congrArg (fun y : Letters k S.labels.Label => -y)
      (selectedLHActualOperationFeed_coreOn21 S C hp ne)) p

#print axioms selectedLHActualProjectFeed_taylorOnSupport21
#print axioms selectedLHActualOperationFeed_negTaylorOnSupport21
#print axioms selectedLHActualProjectFeed_expandOn21
#print axioms selectedLHActualOperationFeed_negInsertOn21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

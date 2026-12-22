import HigherReconstruction.LYNamed

/-! Forward path preservation, not reflection of a path after taking a
coordinate. This is the original selected mixed quiver, with a length
read on each surviving output. Both the length-preserving homotopy and
the length-one drop of its binary perturbation use this statement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T)

abbrev SelectedPathLength21 (i j : Slot.{0}) (n : ℕ) :=
  Supported k (fun w : List (Letter S) => (inc S).Path i j w ∧ w.length = n)

private theorem selectedWordListSumMem21 {V : Submodule k (Words k (Letter S))}
    (xs : List (Words k (Letter S))) (m : ∀ x ∈ xs, x ∈ V) : xs.sum ∈ V := by
  induction xs with
  | nil => exact V.zero_mem
  | cons x xs ih =>
      exact V.add_mem (m x (by simp))
        (ih (fun y hy => m y (List.mem_cons_of_mem _ hy)))

theorem selectedRawEncodedPathOne21 (i j : Slot.{0}) (n : ℤ) (x : (Ch S i j).X n) :
    letter (encode S i j n x) ∈ SelectedPathLength21 S i j 1 := by
  refine supported_imp (word_slot (encode S i j n x)) ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨⟨hi,hj⟩,_⟩ := encode_typed S i j n x a ha
  exact ⟨.cons hi hj (.nil _),rfl⟩

theorem selectedPathLength_mul21 {i j l : Slot.{0}} {p q : ℕ}
    {x y : Words k (Letter S)}
    (hx : x ∈ SelectedPathLength21 S i j p) (hy : y ∈ SelectedPathLength21 S j l q) :
    x * y ∈ SelectedPathLength21 S i l (p+q) := by
  refine supported_mul hx hy ?_
  rintro u v ⟨up,hu⟩ ⟨vp,hv⟩
  exact ⟨path_join up vp, by rw [List.length_append,hu,hv]⟩

private theorem selectedCutProductPath21 (f : List (Letter S) → Letters k (Letter S))
    (head : ∀ {i j w}, (inc S).Path i j w →
      letter (f w) ∈ SelectedPathLength21 S i j w.length)
    (parts : List (List (Letter S))) (i j : Slot.{0})
    (p : (inc S).Path i j parts.flatten) :
    (parts.map (letter ∘ f)).prod ∈ SelectedPathLength21 S i j parts.flatten.length := by
  induction parts generalizing i j with
  | nil =>
      change (1 : Words k (Letter S)) ∈ SelectedPathLength21 S i j 0
      rw [← word_nil]
      exact supported_word ⟨p,rfl⟩
  | cons u us ih =>
      have hp : (inc S).Path i j (u ++ us.flatten) := p
      obtain ⟨t,pu,pus⟩ := Composable.cut hp
      simpa only [List.map_cons, List.prod_cons, Function.comp_apply,
        List.flatten_cons, List.length_append] using
        selectedPathLength_mul21 S (head pu) (ih t j pus)

theorem selectedExpandPathLength21 (f : List (Letter S) → Letters k (Letter S))
    (head : ∀ {i j w}, (inc S).Path i j w →
      letter (f w) ∈ SelectedPathLength21 S i j w.length)
    {i j : Slot.{0}} {w : List (Letter S)} (p : (inc S).Path i j w) :
    expand f (word w) ∈ SelectedPathLength21 S i j w.length := by
  rw [expand_word]
  apply selectedWordListSumMem21 S
  intro z hz
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hz
  have he := (cut_blocks hxs).1
  have h : (inc S).Path i j xs.flatten := he.symm ▸ p
  have q := selectedCutProductPath21 S f head xs i j h
  rw [he] at q
  exact q

theorem selectedMarkedPathDrop21 (F : Words k (Letter S) →ₗ[k] Words k (Letter S))
    (suffix : ∀ {i j w}, (inc S).Path i j w →
      F (word w) ∈ SelectedPathLength21 S i j w.length)
    (c : List (Letter S) → Letters k (Letter S)) (d : ℕ)
    (site : ∀ {i j w}, (inc S).Path i j w →
      letter (c w) ∈ Supported k
        (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+d = w.length))
    {i j : Slot.{0}} {w : List (Letter S)} (p : (inc S).Path i j w) :
    marked F (parity (g S)) c (word w) ∈ Supported k
      (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+d = w.length) := by
  rw [marked_word]
  apply selectedWordListSumMem21 S
  intro z hz
  obtain ⟨⟨l,u,r⟩,hs,rfl⟩ := List.mem_map.mp hz
  have flat := (mem_insertionSites.mp hs).1
  have all : (inc S).Path i j (l ++ (u ++ r)) := by
    rw [← List.append_assoc]
    exact flat.symm ▸ p
  obtain ⟨a,pl,pur⟩ := Composable.cut (p:=l) (q:=u++r) all
  obtain ⟨b,pu,pr⟩ := Composable.cut (p:=u) (q:=r) pur
  have left : parity (g S) (word l) ∈ SelectedPathLength21 S i a l.length := by
    rw [parity_word]
    exact Submodule.smul_mem _ _ (supported_word ⟨pl,rfl⟩)
  have first : parity (g S) (word l) * letter (c u) ∈ Supported k
      (fun v : List (Letter S) => (inc S).Path i b v ∧ v.length+d = l.length+u.length) := by
    refine supported_mul left (site pu) ?_
    rintro x y ⟨xp,hx⟩ ⟨yp,hy⟩
    exact ⟨path_join xp yp, by rw [List.length_append]; omega⟩
  have len := congrArg List.length flat
  simp only [List.length_append] at len
  change parity (g S) (word l) * letter (c u) * F (word r) ∈ _
  refine supported_mul first (suffix pr) ?_
  rintro x y ⟨xp,hx⟩ ⟨yp,hy⟩
  exact ⟨path_join xp yp, by rw [List.length_append]; omega⟩

#print axioms selectedRawEncodedPathOne21
#print axioms selectedPathLength_mul21
#print axioms selectedExpandPathLength21
#print axioms selectedMarkedPathDrop21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

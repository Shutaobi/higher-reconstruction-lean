import HigherReconstruction.LQProof

/-! The native mixed bar cut carries its *actual* middle slot. No auxiliary
word model and no new sum over all objects is needed to type a split. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

universe u v
variable {A : Type u} {O : Type v}

/-- The matrix row at the right edge of the original prefix. The empty
prefix keeps the original row, including at a repeated object label. -/
def relativePrefixBoundary21 (H : Incidence A O) (i : O) : List A → O
  | [] => i
  | a :: l => relativePrefixBoundary21 H (H.target a) l

variable (H : Incidence A O)

theorem relativePrefixBoundary_path21 {i j : O} {w : List A} (p : H.Path i j w) :
    relativePrefixBoundary21 H i w = j := by
  induction p with
  | nil => rfl
  | cons hs ht tail ih =>
      simpa only [relativePrefixBoundary21, ht] using ih

/-- Keep this particular original summand of `splits w`, with its
canonical shared slot and its unchanged left and right lists. -/
theorem relativeSplit_boundary21 {i j : O} {w l r : List A} (p : H.Path i j w)
    (h : (l,r) ∈ BarTriangular.splits w) :
    H.Path i (relativePrefixBoundary21 H i l) l ∧
      H.Path (relativePrefixBoundary21 H i l) j r := by
  have hword : H.Path i j (l ++ r) := by
    rw [BarTriangular.mem_splits.mp h]
    exact p
  obtain ⟨m, hl, hr⟩ := cut (G := H) hword
  rw [relativePrefixBoundary_path21 H hl]
  exact ⟨hl, hr⟩

theorem relativeSplit_unique_boundary21 {i j : O} {w l r : List A} (p : H.Path i j w)
    (h : (l,r) ∈ BarTriangular.splits w) :
    ∃! m, H.Path i m l ∧ H.Path m j r :=
  ⟨relativePrefixBoundary21 H i l, relativeSplit_boundary21 H p h,
    fun _ q => (relativePrefixBoundary_path21 H q.1).symm⟩

/-- For either ordered cross singleton, the two original cuts are
encoded in the original order, first with row i, then with column j. -/
theorem relativeSingleton_boundaries21 {i j : O} {a : A}
    (hi : H.source a = i) (hj : H.target a = j) :
    H.Path i j [a] ∧
      (BarTriangular.splits [a]).map (fun p => relativePrefixBoundary21 H i p.1) =
        [i,j] :=
  ⟨.cons hi hj (.nil j), congrArg (fun y => [i,y]) hj⟩

#print axioms relativePrefixBoundary_path21
#print axioms relativeSplit_boundary21
#print axioms relativeSplit_unique_boundary21
#print axioms relativeSingleton_boundaries21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

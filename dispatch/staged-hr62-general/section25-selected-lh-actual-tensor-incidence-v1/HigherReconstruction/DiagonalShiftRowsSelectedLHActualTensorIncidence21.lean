import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnarySideConditions21

/-! The actual P and I of the selected model preserve incident endpoints,
length and integer suspended degree. Their parity maps are the literal
ones on the source and target labels. No parity claim about a different
ambient model or the perturbed A is needed to prove these identities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

section Diagonal
variable {k A B O : Type} [Field k]

private theorem selectedLHDiagonalWordCons21 (f : Letters k A →ₗ[k] Letters k B)
    (a : A) (w : List A) :
    BarTriangular.diagonal f (word (a::w)) =
      letter (f (Finsupp.single a 1)) * BarTriangular.diagonal f (word w) := by
  rw [BarTriangular.diagonal_word, BarTriangular.diagonal_word, List.map_cons, List.prod_cons]

private theorem selectedLHDiagonalWordGrade21 (f : Letters k A →ₗ[k] Letters k B)
    (p : A → ℤ) (q : B → ℤ)
    (g : ∀ a b, b ∈ (f (Finsupp.single a 1)).support → q b = p a) (w : List A) :
    BarTriangular.diagonal f (word w) ∈ Homogeneous k q (degree p w) := by
  induction w with
  | nil =>
      rw [word_nil, map_one, ← word_nil]
      exact word_grade q []
  | cons a w ih =>
      rw [selectedLHDiagonalWordCons21]
      exact grade_mul (letter_grade (g a)) ih

private theorem selectedLHDiagonalWordIncidence21 (f : Letters k A →ₗ[k] Letters k B)
    (L : Incidence A O) (R : Incidence B O) (p : A → ℤ) (q : B → ℤ)
    (h : ∀ a b, b ∈ (f (Finsupp.single a 1)).support →
      (R.source b = L.source a ∧ R.target b = L.target a) ∧ q b = p a)
    {i j : O} {w : List A} (path : L.Path i j w) :
    BarTriangular.diagonal f (word w) ∈ Supported k
      (fun v : List B => (R.Path i j v ∧ v.length = w.length) ∧ degree q v = degree p w) := by
  induction path with
  | nil i =>
      rw [word_nil, map_one, ← word_nil]
      exact supported_word ⟨⟨.nil _,rfl⟩,rfl⟩
  | @cons i t j a w hi ht path ih =>
      rw [selectedLHDiagonalWordCons21]
      have one : letter (f (Finsupp.single a 1)) ∈ Supported k
          (fun v : List B => (R.Path i t v ∧ v.length = 1) ∧ degree q v = p a) := by
        apply combination_mem
        intro b hb
        obtain ⟨⟨hs,ht'⟩,hg⟩ := h a b hb
        exact supported_word
          ⟨⟨.cons (hs.trans hi) (ht'.trans ht) (.nil _),rfl⟩, by simpa [degree] using hg⟩
      apply supported_mul one ih
      intro l r hl hr
      refine ⟨⟨path_join hl.1.1 hr.1.1,?_⟩,?_⟩
      · simp only [List.length_append, hl.1.2, hr.1.2, List.length_cons]
        omega
      · rw [degree_append, hl.2, hr.2]
        rfl

end Diagonal

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHOriginalProjectionAtom21 (a : Letter S) (b : S.labels.Label)
    (h : b ∈ (selectedUnitSDRUnary21 S C (Finsupp.single a 1)).support) :
    (S.matrixIncidence.source b = (inc S).source a ∧
      S.matrixIncidence.target b = (inc S).target a) ∧ S.labels.degree b = g S a := by
  rcases a with ⟨⟨i,j⟩,n,a⟩
  change b ∈ (selectedUnitSDRUnary21 S C (Finsupp.single (pos S i j n a) 1)).support at h
  rw [← encode_atom, selectedUnitSDRUnary_at21] at h
  exact S.typed i j n _ b h

private theorem selectedLHOriginalInclusionAtom21 (a : S.labels.Label) (b : Letter S)
    (h : b ∈ (selectedLHCohomologyInclusionUnary21 S C (Finsupp.single a 1)).support) :
    ((inc S).source b = S.matrixIncidence.source a ∧
      (inc S).target b = S.matrixIncidence.target a) ∧ g S b = S.labels.degree a := by
  rcases a with ⟨⟨j,i⟩,n,a⟩
  have e : S.row i j n (S.basis i j n a) = Finsupp.single (S.place i j n a) 1 := by
    rw [ShiftRows.row, Module.Basis.repr_self, Finsupp.embDomain_single]
  change b ∈ (selectedLHCohomologyInclusionUnary21 S C
    (Finsupp.single (S.place i j n a) 1)).support at h
  rw [← e, selectedLHCohomologyInclusionUnary_at21] at h
  exact encode_typed S i j n _ b h

theorem selectedLHTensorProjection_incidenceGrade21 {i j : Slot.{0}} {w : List (Letter S)}
    (path : (inc S).Path i j w) :
    selectedLHTensorProjection21 S C (word w) ∈ Supported k
      (fun v : List S.labels.Label =>
        (S.matrixIncidence.Path i j v ∧ v.length = w.length) ∧
          degree S.labels.degree v = degree (g S) w) :=
  selectedLHDiagonalWordIncidence21 (selectedUnitSDRUnary21 S C) (inc S) S.matrixIncidence
    (g S) S.labels.degree (selectedLHOriginalProjectionAtom21 S C) path

theorem selectedLHTensorInclusion_incidenceGrade21 {i j : Slot.{0}} {w : List S.labels.Label}
    (path : S.matrixIncidence.Path i j w) :
    selectedLHTensorInclusion21 S C (word w) ∈ Supported k
      (fun v : List (Letter S) => ((inc S).Path i j v ∧ v.length = w.length) ∧
        degree (g S) v = degree S.labels.degree w) :=
  selectedLHDiagonalWordIncidence21 (selectedLHCohomologyInclusionUnary21 S C)
    S.matrixIncidence (inc S) S.labels.degree (g S) (selectedLHOriginalInclusionAtom21 S C) path

theorem selectedLHTensorProjection_parity21 :
    (parity S.labels.degree).comp (selectedLHTensorProjection21 S C) =
      (selectedLHTensorProjection21 S C).comp (parity (g S)) := by
  apply HHBarMap.ext_word
  intro w
  have h : selectedLHTensorProjection21 S C (word w) ∈
      Homogeneous k S.labels.degree (degree (g S) w) :=
    selectedLHDiagonalWordGrade21 (selectedUnitSDRUnary21 S C) (g S) S.labels.degree
      (fun a b e => (selectedLHOriginalProjectionAtom21 S C a b e).2) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, parity_grade h, parity_word, map_smul]

theorem selectedLHTensorInclusion_parity21 :
    (parity (g S)).comp (selectedLHTensorInclusion21 S C) =
      (selectedLHTensorInclusion21 S C).comp (parity S.labels.degree) := by
  apply HHBarMap.ext_word
  intro w
  have h : selectedLHTensorInclusion21 S C (word w) ∈
      Homogeneous k (g S) (degree S.labels.degree w) :=
    selectedLHDiagonalWordGrade21 (selectedLHCohomologyInclusionUnary21 S C) S.labels.degree (g S)
      (fun a b e => (selectedLHOriginalInclusionAtom21 S C a b e).2) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, parity_grade h, parity_word, map_smul]

#print axioms selectedLHTensorProjection_incidenceGrade21
#print axioms selectedLHTensorInclusion_incidenceGrade21
#print axioms selectedLHTensorProjection_parity21
#print axioms selectedLHTensorInclusion_parity21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

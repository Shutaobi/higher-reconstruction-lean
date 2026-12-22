import HigherReconstruction.DiagonalShiftRowsSelectedLHActualProjectionNormalized21

/-! Interior strict unitality for the same transferred operation A δ I.
The original I puts the given target marker at a fixed position in the
actual input; it does not change either side's length. The two touching
binary terms cancel. The genuinely remaining terms have the actual
raw mark and length at least two, so the now normalized A has zero core. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHActualInclusionDistinguished21 {i u j : Slot.{0}}
    {l r : List S.labels.Label} (p : S.matrixIncidence.Path i u l)
    (q : S.matrixIncidence.Path u j r) :
    selectedLHTensorInclusion21 S C (word ((l++[S.unitLabel u])++r)) ∈
      Supported k (selectedLHDistinguishedPath21 S i u j l.length r.length) := by
  let f := selectedLHCohomologyInclusionUnary21 S C
  let I := BarTriangular.diagonal f
  have e : I (word [S.unitLabel u]) = word [one S u] := by
    change BarTriangular.diagonal f (word [S.unitLabel u]) = _
    rw [BarTriangular.diagonal_word]
    change letter (selectedLHCohomologyInclusionUnary21 S C
      (Finsupp.single (S.unitLabel u) 1)) * 1 = word [one S u]
    rw [mul_one, selectedLHActualInclusionUnit21, letter_single, one_smul]
  have hp : I (word l) ∈ SelectedPathLength21 S i u l.length :=
    supported_imp (selectedLHTensorInclusion_incidenceGrade21 S C p) (fun _ h => h.1)
  have hq : I (word r) ∈ SelectedPathLength21 S u j r.length :=
    supported_imp (selectedLHTensorInclusion_incidenceGrade21 S C q) (fun _ h => h.1)
  change I (word ((l++[S.unitLabel u])++r)) ∈ _
  rw [word_append, word_append, map_mul, map_mul, e]
  have hu : word (k:=k) [one S u] ∈ Supported k (fun v : List (Letter S) => v = [one S u]) :=
    supported_word rfl
  have h := supported_mul hp hu (R := fun v : List (Letter S) =>
      ∃ a, (inc S).Path i u a ∧ a.length = l.length ∧ v = a++[one S u])
    (fun a b pa hb => ⟨a,pa.1,pa.2,congrArg (List.append a) hb⟩)
  refine supported_mul h hq ?_
  intro a b ha hb
  obtain ⟨c,cp,cn,rfl⟩ := ha
  exact ⟨c,b,cp,hb.1,cn,hb.2,rfl⟩

theorem selectedLHActualOperationTaylor_interiorHigherUnitZero21 {i u j : Slot.{0}}
    {l r : List S.labels.Label} (p : S.matrixIncidence.Path i u l)
    (q : S.matrixIncidence.Path u j r) (hl : l ≠ []) (hr : r ≠ []) :
    selectedLHOperationTaylor21 S C ((l++[S.unitLabel u])++r) = 0 := by
  let R : Words k (Letter S) →ₗ[k] Letters k S.labels.Label :=
    corestrict.comp (selectedLHPerturbedProjection21 S C)
  let f := R.comp (selectedLHBinaryPerturbation21 S)
  have x := selectedLHActualInclusionDistinguished21 S C p q
  have z : f (selectedLHTensorInclusion21 S C (word ((l++[S.unitLabel u])++r))) = 0 := by
    apply BarVariation.linear_kill f _ x
    intro v hv
    obtain ⟨a,b,pa,pb,ha,hb,he⟩ := hv
    have na : a ≠ [] := by
      intro e
      exact hl (List.length_eq_zero_iff.mp (ha.symm.trans (congrArg List.length e)))
    have nb : b ≠ [] := by
      intro e
      exact hr (List.length_eq_zero_iff.mp (hb.symm.trans (congrArg List.length e)))
    have pu : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
    have py := path_join (path_join pa pu) pb
    change R (selectedLHBinaryPerturbation21 S (word v)) = 0
    rw [he]
    have hs : selectedLHBinaryPerturbation21 S (word ((a++[one S u])++b)) ∈
        Supported k (fun w => ((inc S).Path i j w ∧ one S u ∈ w) ∧ 2 ≤ w.length) := by
      have h := supported_inter (selectedLHBinaryPerturbation_path21 S py)
        (selectedLHActualBinaryInterior_keepsMarker21 S pa pb na nb)
      apply supported_imp h
      intro w hw
      refine ⟨⟨hw.1.1,hw.2⟩,?_⟩
      have al := List.length_pos_iff.mpr na
      have bl := List.length_pos_iff.mpr nb
      have e := hw.1.2
      simp only [List.length_append,List.length_cons,List.length_nil] at e
      omega
    apply BarVariation.linear_kill R _ hs
    intro w hw
    exact selectedLHActualProjectionTaylor_higherUnitZero21 S C hw.1.1 hw.1.2 hw.2
  change -(f (selectedLHTensorInclusion21 S C (word ((l++[S.unitLabel u])++r)))) = 0
  rw [z, neg_zero]

#print axioms selectedLHActualOperationTaylor_interiorHigherUnitZero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

import HigherReconstruction.DiagonalShiftRowsSelectedLHActualProjectionNormalized21

/-! Endpoint strict unitality of the actual transferred operation A δ I.
At an endpoint δ deletes the unit once. The corresponding whole term
is I of the shortened original word, so AI=id and the singleton
projection kills it in arity at least three. The other term still has
the same literal unit and at least two letters, and is killed by the
actual normalized projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private abbrev selectedLHActualCoreMap21 : Words k (Letter S) →ₗ[k] Letters k S.labels.Label :=
  corestrict.comp (selectedLHPerturbedProjection21 S C)

private theorem selectedLHActualCoreMap_killsMarker21 {i u j : Slot.{0}}
    {x : Words k (Letter S)}
    (hx : x ∈ Supported k (fun v => ((inc S).Path i j v ∧ one S u ∈ v) ∧ 2 ≤ v.length)) :
    selectedLHActualCoreMap21 S C x = 0 := by
  apply BarVariation.linear_kill (selectedLHActualCoreMap21 S C) _ hx
  intro v h
  exact selectedLHActualProjectionTaylor_higherUnitZero21 S C h.1.1 h.1.2 h.2

private theorem selectedLHActualCoreMap_inclusionLong21 (w : List S.labels.Label)
    (hw : 2 ≤ w.length) :
    selectedLHActualCoreMap21 S C (selectedLHTensorInclusion21 S C (word w)) = 0 := by
  have e := LinearMap.congr_fun (selectedLHPerturbedProjection_inclusion21 S C) (word w)
  change selectedLHPerturbedProjection21 S C (selectedLHTensorInclusion21 S C (word w)) =
    word w at e
  change corestrict (selectedLHPerturbedProjection21 S C
    (selectedLHTensorInclusion21 S C (word w))) = 0
  rw [e, corestrict_word]
  cases w with
  | nil => rfl
  | cons a w =>
      cases w with
      | nil => simp at hw
      | cons b w => rfl

private theorem selectedLHActualTensorInclusion_wordAppend21 (l r : List S.labels.Label) :
    selectedLHTensorInclusion21 S C (word (l++r)) =
      selectedLHTensorInclusion21 S C (word l) * selectedLHTensorInclusion21 S C (word r) := by
  let f := selectedLHCohomologyInclusionUnary21 S C
  change BarTriangular.diagonal f (word (l++r)) =
    BarTriangular.diagonal f (word l) * BarTriangular.diagonal f (word r)
  rw [word_append, map_mul]

private theorem selectedLHActualTensorInclusion_unitWord21 (u : Slot.{0}) :
    selectedLHTensorInclusion21 S C (word [S.unitLabel u]) = word [one S u] := by
  change BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C)
    (word [S.unitLabel u]) = _
  rw [BarTriangular.diagonal_word]
  change letter (selectedLHCohomologyInclusionUnary21 S C (Finsupp.single (S.unitLabel u) 1)) *
    1 = word [one S u]
  rw [mul_one, selectedLHActualInclusionUnit21, letter_single, one_smul]

private theorem selectedLHActualBinaryFixedPathLinear21 {i j : Slot.{0}} {n : ℕ}
    {x : Words k (Letter S)} (hx : x ∈ SelectedPathLength21 S i j n) :
    selectedLHBinaryPerturbation21 S x ∈ Supported k
      (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+1 = n) := by
  apply map_mem_of_single (selectedLHBinaryPerturbation21 S) _
  intro v hv
  have h : (inc S).Path i j (FreeMonoid.toList v) ∧ (FreeMonoid.toList v).length = n :=
    (Finsupp.mem_supported k _).mp hx hv
  change selectedLHBinaryPerturbation21 S (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHBinaryPerturbation_path21 S h.1) (fun _ t => ⟨t.1,t.2.trans h.2⟩)

theorem selectedLHActualOperationTaylor_leftHigherUnitZero21 {u j : Slot.{0}}
    {w : List S.labels.Label} (p : S.matrixIncidence.Path u j w) (hw : 2 ≤ w.length) :
    selectedLHOperationTaylor21 S C (S.unitLabel u::w) = 0 := by
  let x := selectedLHTensorInclusion21 S C (word w)
  have hx := selectedLHTensorInclusion_incidenceGrade21 S C p
  have hx' : x ∈ Supported k (fun v : List (Letter S) => (inc S).Path u j v ∧ v ≠ []) := by
    refine supported_imp hx ?_
    intro v h
    refine ⟨h.1.1,?_⟩
    intro e
    have hv := h.1.2
    rw [e] at hv
    change 0 = w.length at hv
    omega
  have hs : x ∈ SelectedPathLength21 S u j w.length :=
    supported_imp hx (fun _ h => h.1)
  have mark : word (k:=k) [one S u] ∈ Supported k (fun v : List (Letter S) => v = [one S u]) :=
    supported_word rfl
  have up : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
  have keep : word [one S u] * selectedLHBinaryPerturbation21 S x ∈
      Supported k (fun v => ((inc S).Path u j v ∧ one S u ∈ v) ∧ 2 ≤ v.length) := by
    refine supported_mul mark (selectedLHActualBinaryFixedPathLinear21 S hs) ?_
    intro a b ha hb
    subst a
    obtain ⟨pb,nb⟩ := hb
    refine ⟨⟨path_join up pb,List.mem_append_left b (by simp)⟩,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  change -(selectedLHActualCoreMap21 S C (selectedLHBinaryPerturbation21 S
    (selectedLHTensorInclusion21 S C (word ([S.unitLabel u]++w))))) = 0
  rw [selectedLHActualTensorInclusion_wordAppend21, selectedLHActualTensorInclusion_unitWord21]
  change -(selectedLHActualCoreMap21 S C (selectedLHBinaryPerturbation21 S (word [one S u]*x))) = 0
  rw [selectedLHActualBinaryLeftUnitLinear21 S hx', map_sub,
    selectedLHActualCoreMap_killsMarker21 S C keep]
  change -(selectedLHActualCoreMap21 S C (selectedLHTensorInclusion21 S C (word w)) - 0) = 0
  rw [selectedLHActualCoreMap_inclusionLong21 S C w hw, sub_zero, neg_zero]

theorem selectedLHActualOperationTaylor_rightHigherUnitZero21 {i u : Slot.{0}}
    {w : List S.labels.Label} (p : S.matrixIncidence.Path i u w) (hw : 2 ≤ w.length) :
    selectedLHOperationTaylor21 S C (w++[S.unitLabel u]) = 0 := by
  let x := selectedLHTensorInclusion21 S C (word w)
  have hx := selectedLHTensorInclusion_incidenceGrade21 S C p
  have hx' : x ∈ Supported k (fun v : List (Letter S) =>
      (inc S).Path i u v ∧ v ≠ [] ∧ degree (g S) v = degree S.labels.degree w) := by
    refine supported_imp hx ?_
    intro v h
    refine ⟨h.1.1,?_,h.2⟩
    intro e
    have hv := h.1.2
    rw [e] at hv
    change 0 = w.length at hv
    omega
  have hs : x ∈ SelectedPathLength21 S i u w.length :=
    supported_imp hx (fun _ h => h.1)
  have mark : word (k:=k) [one S u] ∈ Supported k (fun v : List (Letter S) => v = [one S u]) :=
    supported_word rfl
  have up : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
  have keep : selectedLHBinaryPerturbation21 S x * word [one S u] ∈
      Supported k (fun v => ((inc S).Path i u v ∧ one S u ∈ v) ∧ 2 ≤ v.length) := by
    refine supported_mul (selectedLHActualBinaryFixedPathLinear21 S hs) mark ?_
    intro a b ha hb
    subst b
    obtain ⟨pa,na⟩ := ha
    refine ⟨⟨path_join pa up,List.mem_append_right a (by simp)⟩,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  change -(selectedLHActualCoreMap21 S C (selectedLHBinaryPerturbation21 S
    (selectedLHTensorInclusion21 S C (word (w++[S.unitLabel u]))))) = 0
  rw [selectedLHActualTensorInclusion_wordAppend21, selectedLHActualTensorInclusion_unitWord21]
  change -(selectedLHActualCoreMap21 S C (selectedLHBinaryPerturbation21 S (x*word [one S u]))) = 0
  rw [selectedLHActualBinaryRightUnitLinear21 S hx', map_sub, map_smul,
    selectedLHActualCoreMap_killsMarker21 S C keep]
  change -(0 - koszulSign k (degree S.labels.degree w) • selectedLHActualCoreMap21 S C
    (selectedLHTensorInclusion21 S C (word w))) = 0
  rw [selectedLHActualCoreMap_inclusionLong21 S C w hw, smul_zero, sub_zero, neg_zero]

#print axioms selectedLHActualOperationTaylor_leftHigherUnitZero21
#print axioms selectedLHActualOperationTaylor_rightHigherUnitZero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

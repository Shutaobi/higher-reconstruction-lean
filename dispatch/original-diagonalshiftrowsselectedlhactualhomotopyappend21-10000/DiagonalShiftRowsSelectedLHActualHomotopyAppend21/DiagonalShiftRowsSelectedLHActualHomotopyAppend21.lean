import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorSides21
import HigherReconstruction.HHArityUnary

/-! The actual selected relative homotopy on concatenations. The frozen
insertion-site split is used before discarding the nonunary h-rows.
The right factor is the same selected IP, not a second tensor homotopy.
This is the identity used at a distinguished literal objectwise unit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHParityWordAppend21 (l r : List (Letter S)) :
    parity (g S) (word (l++r) : Words k (Letter S)) =
      parity (g S) (word l) * parity (g S) (word r) := by
  rw [parity_word, parity_word, parity_word, degree_append, BarMarked.koszulSign_add,
    word_append, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Separate the actual leading unary mark from the signs on all the
trailing marks, retaining the termwise right projector. -/
theorem selectedLHBarHomotopy_wordCons21 (a : Letter S) (w : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word (a::w)) =
      letter (selectedLHHomotopyRows21 S C [a]) * expand (selectedLHProjectorRows21 S C) (word w) +
      parity (g S) (word [a]) * selectedLHBarHomotopy21 S C (word w) := by
  let K : Words k (Letter S) →ₗ[k] Words k (Letter S) := expand (selectedLHProjectorRows21 S C)
  let σ : Words k (Letter S) →ₗ[k] Words k (Letter S) := parity (g S)
  let h : List (Letter S) → Letters k (Letter S) := selectedLHHomotopyRows21 S C
  have lead : ((splits w).map (fun z => markAt K σ h ([],a::z.1,z.2))).sum =
      letter (h [a]) * K (word w) := by
    cases w with
    | nil =>
        simp only [splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        change parity (g S) (word ([] : List (Letter S))) * letter (h [a]) * K (word []) =
          letter (h [a]) * K (word [])
        rw [word_nil, parity_one, one_mul]
    | cons b w =>
        simp only [splits, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have z : ((splits w).map (fun t => markAt K σ h ([],a::b::t.1,t.2))).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
          have e : h (a::b::t.1) = 0 := rfl
          simp only [markAt, e, map_zero, mul_zero, zero_mul]
        rw [z, add_zero]
        change parity (g S) (word ([] : List (Letter S))) * letter (h [a]) * K (word (b::w)) =
          letter (h [a]) * K (word (b::w))
        rw [word_nil, parity_one, one_mul]
  have trail (ts : List (ThreePieces (Letter S))) :
      (ts.map (fun z => markAt K σ h (a::z.1,z.2.1,z.2.2))).sum =
        σ (word [a]) * (ts.map (markAt K σ h)).sum := by
    induction ts with
    | nil => simp
    | cons p ps ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]
        apply congrArg (fun x => x + σ (word [a]) * (ps.map (markAt K σ h)).sum)
        change σ (word (a::p.1)) * letter (h p.2.1) * K (word p.2.2) =
          σ (word [a]) * (σ (word p.1) * letter (h p.2.1) * K (word p.2.2))
        have e : σ (word (a::p.1)) = σ (word [a]) * σ (word p.1) :=
          selectedLHParityWordAppend21 S [a] p.1
        rw [e]
        simp only [mul_assoc]
  change marked K σ h (word (a::w)) =
    letter (h [a]) * K (word w) + σ (word [a]) * marked K σ h (word w)
  rw [marked_word K σ h (a::w), HHArityCone.Word.sites_cons, List.map_append, List.sum_append,
    List.map_map, List.map_map, marked_word K σ h w]
  exact congrArg₂ (· + ·) lead (trail (insertionSites w))

private theorem selectedLHProjectorWordAppend21 (l r : List (Letter S)) :
    expand (selectedLHProjectorRows21 S C) (word (l++r)) =
      expand (selectedLHProjectorRows21 S C) (word l) *
        expand (selectedLHProjectorRows21 S C) (word r) := by
  rw [← selectedLHTensorIP_sameProjector21 S C]
  simp only [LinearMap.comp_apply, selectedLHTensorProjection21, selectedLHTensorInclusion21,
    AlgHom.toLinearMap_apply, word_append, map_mul]

theorem selectedLHBarHomotopy_wordAppend21 (l r : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word (l++r)) =
      selectedLHBarHomotopy21 S C (word l) * expand (selectedLHProjectorRows21 S C) (word r) +
        parity (g S) (word l) * selectedLHBarHomotopy21 S C (word r) := by
  induction l with
  | nil =>
      have z : selectedLHBarHomotopy21 S C 1 = 0 := BarMarked.marked_one _ _ _
      rw [List.nil_append, word_nil, z, parity_one, zero_mul, one_mul, zero_add]
  | cons a l ih =>
      rw [List.cons_append, selectedLHBarHomotopy_wordCons21 S C a (l++r),
        selectedLHBarHomotopy_wordCons21 S C a l, ih, selectedLHProjectorWordAppend21 S C l r]
      have e : parity (g S) (word (a::l) : Words k (Letter S)) =
          parity (g S) (word [a]) * parity (g S) (word l) :=
        selectedLHParityWordAppend21 S [a] l
      rw [e]
      simp only [mul_add, add_mul, mul_assoc, add_assoc]

#print axioms selectedLHBarHomotopy_wordCons21
#print axioms selectedLHBarHomotopy_wordAppend21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

import HigherReconstruction.HRMarkedCFOriginalS1DegreeFilter31

/-! The actual inner/outer arc enumeration is glued to the original
finite parent arc type. Its inverse is exactly membership in the
original internal Finset, not a free assertion about row order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1540000

abbrev CFOriginalS1OutsideArcs31 := {e : ↥G.arcs // e.val ∉ internal G A ∅}
abbrev CFOriginalS1OuterArity31 := 2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2

variable (idx : Axes A.card ≃ ↥(internal G A ∅))
  (outIdx : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G)

def cfOriginalS1RowJoin31 : CFOriginalS1ProductAxes31 A m → ↥G.arcs
  | .inl i => ⟨(idx i).val,(Finset.mem_filter.mp (idx i).property).1⟩
  | .inr j => (outIdx j).val

def cfOriginalS1RowSplit31 (e : ↥G.arcs) : CFOriginalS1ProductAxes31 A m :=
  if h : e.val ∈ internal G A ∅ then .inl (idx.symm ⟨e.val,h⟩) else .inr (outIdx.symm ⟨e,h⟩)

def cfOriginalS1ActualRowOrder31 : CFOriginalS1ProductAxes31 A m ≃ ↥G.arcs where
  toFun := cfOriginalS1RowJoin31 A G idx outIdx
  invFun := cfOriginalS1RowSplit31 A G idx outIdx
  left_inv c := by
    cases c with
    | inl i =>
      simp only [cfOriginalS1RowJoin31,cfOriginalS1RowSplit31,dif_pos (idx i).property]
      have h : (⟨(idx i).val,(idx i).property⟩ : ↥(internal G A ∅)) = idx i := Subtype.ext rfl
      have hi := (congrArg idx.symm h).trans (idx.symm_apply_apply i)
      exact congrArg (Sum.inl : Axes A.card → CFOriginalS1ProductAxes31 A m) hi
    | inr j =>
      simp only [cfOriginalS1RowJoin31,cfOriginalS1RowSplit31,dif_neg (outIdx j).property]
      have h : (⟨(outIdx j).val,(outIdx j).property⟩ : CFOriginalS1OutsideArcs31 A G) = outIdx j :=
        Subtype.ext rfl
      have hj := (congrArg outIdx.symm h).trans (outIdx.symm_apply_apply j)
      exact congrArg (Sum.inr : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1ProductAxes31 A m) hj
  right_inv e := by
    by_cases h : e.val ∈ internal G A ∅
    · apply Subtype.ext
      have hh := congrArg Subtype.val (idx.apply_symm_apply (⟨e.val,h⟩ : ↥(internal G A ∅)))
      simpa only [cfOriginalS1RowJoin31,cfOriginalS1RowSplit31,dif_pos h] using hh
    · have hh := congrArg Subtype.val (outIdx.apply_symm_apply (⟨e,h⟩ : CFOriginalS1OutsideArcs31 A G))
      simpa only [cfOriginalS1RowJoin31,cfOriginalS1RowSplit31,dif_neg h] using hh

theorem cfOriginalS1ActualRowOrder_innerRead31 (i : Axes A.card) :
    ((cfOriginalS1ActualRowOrder31 A G idx outIdx) (.inl i)).val = (idx i).val := rfl

theorem cfOriginalS1ActualRowOrder_case31 (e : ↥G.arcs) :
    decide (e.val.1 ∈ A ∧ inside A ∅ e.val.2) =
      cfOriginalS1AxisInner31 A ((cfOriginalS1ActualRowOrder31 A G idx outIdx).symm e) := by
  change decide (e.val.1 ∈ A ∧ inside A ∅ e.val.2) =
    cfOriginalS1AxisInner31 A (cfOriginalS1RowSplit31 A G idx outIdx e)
  by_cases h : e.val ∈ internal G A ∅
  · have he : e.val.1 ∈ A ∧ inside A ∅ e.val.2 := (Finset.mem_filter.mp h).2
    simp only [cfOriginalS1RowSplit31,dif_pos h,decide_eq_true he,cfOriginalS1AxisInner31,Sum.elim_inl]
  · have he : ¬ (e.val.1 ∈ A ∧ inside A ∅ e.val.2) := fun he =>
      h (Finset.mem_filter.mpr ⟨e.property,he⟩)
    simp only [cfOriginalS1RowSplit31,dif_neg h,decide_eq_false he,cfOriginalS1AxisInner31,Sum.elim_inr]

#print axioms cfOriginalS1ActualRowOrder31
#print axioms cfOriginalS1ActualRowOrder_innerRead31
#print axioms cfOriginalS1ActualRowOrder_case31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace

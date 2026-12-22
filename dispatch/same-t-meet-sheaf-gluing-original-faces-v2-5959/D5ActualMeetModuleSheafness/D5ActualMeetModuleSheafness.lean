import D5ActualMeetModulePresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Meeting each open with W preserves the sheaf condition for the
same original coefficient T. The matching family is glued by T on
the actual intersected cover; no replacement bundle or extra witness
of affine base change is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetSections_isSheaf (W : X.Opens) (T : X.Modules) :
    TopCat.Presheaf.IsSheaf (nativeActualMeetSections W T) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro I U sf compatible
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  let V (i : I) : X.Opens := U i ⊓ W
  let Z : X.Opens := (⨆ i, U i) ⊓ W
  let inc (i : I) : V i ⟶ Z := homOfLE (inf_le_inf (le_iSup U i) le_rfl)
  let z (i : I) : F.val.obj (op (V i)) := sf i
  have cover : Z ≤ ⨆ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx.1
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hi, hx.2⟩⟩
  have hv : TopCat.Presheaf.IsCompatible F.val V z := by
    intro i j
    let P : X.Opens := (U i ⊓ U j) ⊓ W
    let Q : X.Opens := V i ⊓ V j
    have qi : Q ≤ U i := inf_le_left.trans inf_le_left
    have qj : Q ≤ U j := inf_le_right.trans inf_le_left
    have qw : Q ≤ W := inf_le_left.trans inf_le_right
    let e : Q ⟶ P := homOfLE (le_inf (le_inf qi qj) qw)
    let pi : op (V i) ⟶ op P := (homOfLE (show P ≤ V i from inf_le_inf inf_le_left le_rfl)).op
    let pj : op (V j) ⟶ op P := (homOfLE (show P ≤ V j from inf_le_inf inf_le_right le_rfl)).op
    have h := compatible i j
    change F.val.map pi (z i) = F.val.map pj (z j) at h
    have read (k : I) (q : Q ⟶ V k) (p : op (V k) ⟶ op P) :
        F.val.map q.op (z k) = F.val.map e.op (F.val.map p (z k)) := by
      have same : q.op = p ≫ e.op := Subsingleton.elim _ _
      rw [same]
      exact congrArg (fun g : F.val.obj (op (V k)) ⟶ F.val.obj (op Q) => g (z k))
        (F.val.map_comp p e.op)
    have he := congrArg (fun x : F.val.obj (op P) => F.val.map e.op x) h
    exact (read i (TopologicalSpace.Opens.infLELeft (V i) (V j)) pi).trans
      (he.trans (read j (TopologicalSpace.Opens.infLERight (V i) (V j)) pj).symm)
  change ∃! y : F.val.obj (op Z), ∀ i, F.val.map (inc i).op y = z i
  exact F.existsUnique_gluing' V Z inc cover z hv

def nativeActualMeetCoefficientSheaf (W : X.Opens) (T : X.Modules) : X.Modules := by
  refine ⟨nativeActualMeetModulePresheaf W T, ?_⟩
  exact nativeActualMeetSections_isSheaf W T

theorem nativeActualMeetCoefficientSheaf_sections (W : X.Opens) (T : X.Modules) :
    (nativeActualMeetCoefficientSheaf W T).val.presheaf = nativeActualMeetSections W T :=
  rfl

#print axioms nativeActualMeetSections_isSheaf
#print axioms nativeActualMeetCoefficientSheaf
#print axioms nativeActualMeetCoefficientSheaf_sections
end HigherReconstruction.D5ActualAffine
end

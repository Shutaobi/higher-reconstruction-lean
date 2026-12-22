import D5ActualAtlasEval
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Existence and uniqueness of actual section gluing on two actual opens.
This is gluing of sections of the same given sheaf, not identification of a
chart section algebra with global End. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

theorem actualSection_existsUnique_of_twoOpenRestrictions
    (U V W : X.Opens) (hu : U ≤ W) (hv : V ≤ W) (cover : W ≤ U ⊔ V)
    (T : X.Modules) (x : chartSections U T) (y : chartSections V T)
    (compatible : T.val.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x =
      T.val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y) :
    ∃! z : chartSections W T, T.val.map (homOfLE hu).op z = x ∧
      T.val.map (homOfLE hv).op z = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  let O : Bool → X.Opens
    | false => U
    | true => V
  let inc : ∀ i, O i ⟶ W
    | false => homOfLE hu
    | true => homOfLE hv
  let sf : ∀ i, (F.val.obj (op (O i)) : Type u)
    | false => x
    | true => y
  have hc : W ≤ ⨆ i, O i := cover.trans (sup_le (le_iSup O false) (le_iSup O true))
  have hsf : TopCat.Presheaf.IsCompatible F.val O sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact compatible
    · let e : V ⊓ U ⟶ U ⊓ V := homOfLE (inf_comm V U).le
      have h' := congrArg (fun z : F.val.obj (op (U ⊓ V)) => F.val.map e.op z) compatible.symm
      change F.val.map e.op (F.val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y) =
        F.val.map e.op (F.val.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x) at h'
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← F.val.map_comp, ← F.val.map_comp] at h'
      exact h'
    · rfl
  obtain ⟨z,hz,uniq⟩ := F.existsUnique_gluing' O W inc hc sf hsf
  refine ⟨z, ⟨hz false,hz true⟩, ?_⟩
  intro z' hz'
  apply uniq z'
  intro i
  cases i
  · exact hz'.1
  · exact hz'.2

#print axioms actualSection_existsUnique_of_twoOpenRestrictions

end HigherReconstruction.D5ActualAffine
end

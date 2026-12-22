import D5ActualOriginalCechEndActionSlotsLinear
import D5ActualOriginalCechEndActionSlotsOpenRestriction
import D5ActualOriginalCechSectionRestrictionComposition
import D5ActualOriginalCechProductModuleSheaf

/-! A literal End(T) cochain on the original top opening acts on the
restriction of T in each coefficient. The resulting map is an actual
morphism of module sheaves on the same original X. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (n : ℕ)
variable (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)

def nativeD5OriginalCechEndActionTopAddNat :
    T.val.presheaf ⟶ nativeD5OriginalCechProductPresheaf K T n where
  app V := AddCommGrpCat.ofHom
    (nativeD5OriginalCechEndActionSlotsLinear K T V.unop n
      (nativeD5OriginalCechSectionOpenRestriction K (nativeActualMeetEndModuleSheaf T)
        (le_top : V.unop ≤ ⊤) n b)).toAddMonoidHom
  naturality := by
    intro V W f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    let h : W.unop ≤ V.unop := leOfHom f.unop
    let E := nativeActualMeetEndModuleSheaf T
    let B₁ := nativeD5OriginalCechSectionOpenRestriction K E (le_top : V.unop ≤ ⊤) n b
    let B₂ := nativeD5OriginalCechSectionOpenRestriction K E (le_top : W.unop ≤ ⊤) n b
    let zz := nativeActualSectionsRestriction V.unop W.unop h T z
    have s : T.val.presheaf.map f z = zz := by
      change T.val.presheaf.map f z = T.val.presheaf.map (homOfLE h).op z
      exact congrArg (fun g : V ⟶ W => T.val.presheaf.map g z) (Subsingleton.elim _ _)
    have t : nativeD5OriginalCechSectionOpenRestriction K E h n B₁ = B₂ :=
      nativeD5OriginalCechSectionOpenRestriction_comp K E (le_top : V.unop ≤ ⊤) h n b
    change nativeD5OriginalCechEndActionSlots K T W.unop n (T.val.presheaf.map f z) B₂ =
      nativeD5OriginalCechSectionOpenRestriction K T h n
        (nativeD5OriginalCechEndActionSlots K T V.unop n z B₁)
    exact (congrArg₂ (fun x c => nativeD5OriginalCechEndActionSlots K T W.unop n x c) s t.symm).trans
      (nativeD5OriginalCechEndActionSlots_openRestriction K T h n z B₁).symm

def nativeD5OriginalCechEndActionTopMorph :
    T ⟶ nativeD5OriginalCechProductModuleSheaf K T n := by
  refine ⟨PresheafOfModules.homMk (nativeD5OriginalCechEndActionTopAddNat K T n b) ?_⟩
  intro V a z
  exact (nativeD5OriginalCechEndActionSlotsLinear K T V.unop n
    (nativeD5OriginalCechSectionOpenRestriction K (nativeActualMeetEndModuleSheaf T)
      (le_top : V.unop ≤ ⊤) n b)).map_smul a z

theorem nativeD5OriginalCechEndActionTopMorph_sections
    (V : (literalSixChartScheme K).Opens) (z : chartSections V T) :
    ((nativeD5OriginalCechEndActionTopMorph K T n b).val.app (op V) z :
      NativeD5OriginalCechSectionSlots K T V n) =
        nativeD5OriginalCechEndActionSlots K T V n z
          (nativeD5OriginalCechSectionOpenRestriction K (nativeActualMeetEndModuleSheaf T)
            (le_top : V ≤ ⊤) n b) := rfl

#print axioms nativeD5OriginalCechEndActionTopAddNat
#print axioms nativeD5OriginalCechEndActionTopMorph
#print axioms nativeD5OriginalCechEndActionTopMorph_sections
end HigherReconstruction.D5ActualAffine
end

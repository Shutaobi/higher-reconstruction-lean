import D5ActualOriginalCechProductPresheaf

/-! The actual original cochain restrictions compose on the same
native product presheaf; no anchored choices enter this equality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechSectionOpenRestriction_comp {U V W : (literalSixChartScheme K).Opens}
    (h : V ≤ U) (k : W ≤ V) (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T U n) :
    nativeD5OriginalCechSectionOpenRestriction K T k n
        (nativeD5OriginalCechSectionOpenRestriction K T h n c) =
      nativeD5OriginalCechSectionOpenRestriction K T (k.trans h) n c := by
  let F := nativeD5OriginalCechProductPresheaf K T n
  let f : op U ⟶ op V := (homOfLE h).op
  let g : op V ⟶ op W := (homOfLE k).op
  let p : op U ⟶ op W := (homOfLE (k.trans h)).op
  have e : p = f ≫ g := Subsingleton.elim _ _
  have read : F.map p = F.map f ≫ F.map g :=
    (congrArg (fun j : op U ⟶ op W => F.map j) e).trans (F.map_comp f g)
  exact (congrArg (fun j : F.obj (op U) ⟶ F.obj (op W) => j c) read).symm

#print axioms nativeD5OriginalCechSectionOpenRestriction_comp
end HigherReconstruction.D5ActualAffine
end

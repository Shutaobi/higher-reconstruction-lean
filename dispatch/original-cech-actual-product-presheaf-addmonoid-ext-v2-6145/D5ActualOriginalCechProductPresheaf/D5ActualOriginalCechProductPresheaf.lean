import D5ActualOriginalCechSectionOpenRestriction

/-! The actual degree-n product of the original T coefficient
presheaves on the original six-cover. Its object is the existing
dependent section-slot type, and its arrows are the verified
coordinate restrictions (not a substitute cochain model). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechProductPresheaf (n : ℕ) :
    (literalSixChartScheme K).Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (NativeD5OriginalCechSectionSlots K T V.unop n)
  map f := AddCommGrpCat.ofHom (nativeD5OriginalCechSectionOpenRestriction K T (leOfHom f.unop) n)
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    funext s
    let F := (nativeD5OriginalCechCoefficientSheaf K T s.val).val.presheaf
    have e : (homOfLE (leOfHom (𝟙 U).unop)).op = 𝟙 U := Subsingleton.elim _ _
    exact congrArg (fun q : F.obj U ⟶ F.obj U => q (c s))
      ((congrArg (fun q : U ⟶ U => F.map q) e).trans (F.map_id U))
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    funext s
    let F := (nativeD5OriginalCechCoefficientSheaf K T s.val).val.presheaf
    let p : U ⟶ V := (homOfLE (leOfHom f.unop)).op
    let q : V ⟶ W := (homOfLE (leOfHom g.unop)).op
    have e : (homOfLE (leOfHom (f ≫ g).unop)).op = p ≫ q := Subsingleton.elim _ _
    exact congrArg (fun j : F.obj U ⟶ F.obj W => j (c s))
      ((congrArg (fun j : U ⟶ W => F.map j) e).trans (F.map_comp p q))

theorem nativeD5OriginalCechProductPresheaf_map_apply (n : ℕ)
    {U V : (literalSixChartScheme K).Opensᵒᵖ} (f : U ⟶ V)
    (c : NativeD5OriginalCechSectionSlots K T U.unop n) (s : Intersection 6 n) :
    ((nativeD5OriginalCechProductPresheaf K T n).map f c :
      NativeD5OriginalCechSectionSlots K T V.unop n) s =
      (nativeD5OriginalCechCoefficientSheaf K T s.val).val.presheaf.map f (c s) := by
  let F := (nativeD5OriginalCechCoefficientSheaf K T s.val).val.presheaf
  have e : (homOfLE (leOfHom f.unop)).op = f := Subsingleton.elim _ _
  exact congrArg (fun q : U ⟶ V => F.map q (c s)) e

theorem nativeD5OriginalCechProductPresheaf_openRestriction (n : ℕ)
    {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)
    (c : NativeD5OriginalCechSectionSlots K T V n) :
    ((nativeD5OriginalCechProductPresheaf K T n).map (homOfLE h).op c :
      NativeD5OriginalCechSectionSlots K T W n) =
      nativeD5OriginalCechSectionOpenRestriction K T h n c := rfl

#print axioms nativeD5OriginalCechProductPresheaf
#print axioms nativeD5OriginalCechProductPresheaf_map_apply
#print axioms nativeD5OriginalCechProductPresheaf_openRestriction
end HigherReconstruction.D5ActualAffine
end

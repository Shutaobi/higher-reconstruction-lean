import D5ActualOriginalCechProductPresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Glue a matching family of the actual original coefficient
products coordinate by coordinate. Each coordinate glues in the
already constructed original T section sheaf on the open met
with its own support; uniqueness is also coordinatewise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechProductPresheaf_isSheaf (n : ℕ) :
    TopCat.Presheaf.IsSheaf (nativeD5OriginalCechProductPresheaf K T n) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro I U sf compatible
  let F := nativeD5OriginalCechProductPresheaf K T n
  let Z : (literalSixChartScheme K).Opens := ⨆ i, U i
  let inc (i : I) : U i ⟶ Z := homOfLE (le_iSup U i)
  let C (s : Intersection 6 n) : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (literalSixChartScheme K)) :=
    ⟨(nativeD5OriginalCechCoefficientSheaf K T s.val).val.presheaf,
      (nativeD5OriginalCechCoefficientSheaf K T s.val).isSheaf⟩
  let a (s : Intersection 6 n) (i : I) : (C s).val.obj (op (U i)) :=
    (show NativeD5OriginalCechSectionSlots K T (U i) n from sf i) s
  have compatibleSlots (s : Intersection 6 n) : TopCat.Presheaf.IsCompatible (C s).val U (a s) := by
    intro i j
    let Q := U i ⊓ U j
    let f : op (U i) ⟶ op Q := (TopologicalSpace.Opens.infLELeft (U i) (U j)).op
    let g : op (U j) ⟶ op Q := (TopologicalSpace.Opens.infLERight (U i) (U j)).op
    have eq : F.map f (sf i) = F.map g (sf j) := compatible i j
    have at_s := congrArg (fun z : NativeD5OriginalCechSectionSlots K T Q n => z s) eq
    exact (nativeD5OriginalCechProductPresheaf_map_apply K T n f (sf i) s).symm.trans
      (at_s.trans (nativeD5OriginalCechProductPresheaf_map_apply K T n g (sf j) s))
  have unq (s : Intersection 6 n) :
      ∃! x : (C s).val.obj (op Z), ∀ i, (C s).val.map (inc i).op x = a s i :=
    (C s).existsUnique_gluing' U Z inc le_rfl (a s) (compatibleSlots s)
  let x : NativeD5OriginalCechSectionSlots K T Z n := fun s => Classical.choose (unq s)
  have read (s : Intersection 6 n) :
      (∀ i, (C s).val.map (inc i).op (x s) = a s i) ∧
        ∀ y : (C s).val.obj (op Z), (∀ i, (C s).val.map (inc i).op y = a s i) → y = x s :=
    Classical.choose_spec (unq s)
  change ∃! c : F.obj (op Z), ∀ i, F.map (inc i).op c = sf i
  refine ⟨x, ?_, ?_⟩
  · intro i
    funext s
    exact (nativeD5OriginalCechProductPresheaf_map_apply K T n (inc i).op x s).trans ((read s).1 i)
  · intro y hy
    funext s
    apply (read s).2
    intro i
    exact (nativeD5OriginalCechProductPresheaf_map_apply K T n (inc i).op y s).symm.trans
      (congrArg (fun z : NativeD5OriginalCechSectionSlots K T (U i) n => z s) (hy i))

def nativeD5OriginalCechProductSectionSheaf (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (literalSixChartScheme K)) :=
  ⟨nativeD5OriginalCechProductPresheaf K T n, nativeD5OriginalCechProductPresheaf_isSheaf K T n⟩

#print axioms nativeD5OriginalCechProductPresheaf_isSheaf
#print axioms nativeD5OriginalCechProductSectionSheaf
end HigherReconstruction.D5ActualAffine
end

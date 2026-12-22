import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential

/-! Evaluate the original sheaf-valued signed map on an arbitrary
open W, and read each of its actual slot projections. This is the
existing `delta` with the actual evaluated face maps as coefficients;
it does not compare the cochains to a derived functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

abbrev NativeSameFFiniteCechSheafSlotSections
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : Type u :=
  chartSections W (nativeSameFFiniteCechStructureSlot X s)

local instance nativeSameFCechEvaluationCommRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance nativeSameFCechEvaluationModule
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

def nativeSameFFiniteCechSheafSectionRestrictions :
    Restrictions (B := chartRing W) (NativeSameFFiniteCechSheafSlotSections X W) :=
  fun s (i : Face s) =>
    ((nativeSameFFiniteCechStructureSlotRestriction X
      (Finset.erase_subset i.val s)).val.app (op W)).hom

def nativeSameFFiniteCechSheafSectionCoordinates (n : ℕ)
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n)) :
    Slots (NativeSameFFiniteCechSheafSlotSections X W) n :=
  fun s => ((nativeSameFFiniteStructureCechSheafProj X n s).val.app (op W)).hom x

private def nativeSameFSectionEvalAt {A B : X.Modules} (x : chartSections W A) :
    (A ⟶ B) →+ chartSections W B where
  toFun f := (f.val.app (op W)).hom x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nativeSameFFiniteCechSheafSectionCoordinates_delta (n : ℕ)
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n))
    (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    nativeSameFFiniteCechSheafSectionCoordinates X W (n + 1)
        (((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom x) q =
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n
        (nativeSameFFiniteCechSheafSectionCoordinates X W n x) q := by
  let D := nativeSameFFiniteStructureCechSheafDifferential X n
  let P := nativeSameFFiniteStructureCechSheafProj X (n + 1) q
  let f (i : Face q.val) := nativeSameFFiniteStructureCechSheafProj X n (face q i) ≫
    nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset i.val q.val)
  let ev : (nativeSameFFiniteStructureCechSheafCochains X n ⟶
      nativeSameFFiniteStructureCechSheafFamily X (n + 1) q) →+
      NativeSameFFiniteCechSheafSlotSections X W q.val :=
    nativeSameFSectionEvalAt X W x
  have hp : D ≫ P = ∑ i : Face q.val, sign q.val i.val • f i :=
    nativeSameFFiniteStructureCechSheafDifferential_proj X n q
  change ev (D ≫ P) = delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n
    (nativeSameFFiniteCechSheafSectionCoordinates X W n x) q
  calc
    _ = ev (∑ i : Face q.val, sign q.val i.val • f i) := congrArg (fun m => ev m) hp
    _ = ∑ i : Face q.val, ev (sign q.val i.val • f i) := map_sum ev _ _
    _ = _ := by
      rw [delta_apply]
      apply Finset.sum_congr rfl
      intro i _
      change ev (sign q.val i.val • f i) = sign q.val i.val • ev (f i)
      exact map_zsmul ev (f i) (sign q.val i.val)

#print axioms nativeSameFFiniteCechSheafSectionRestrictions
#print axioms nativeSameFFiniteCechSheafSectionCoordinates_delta
end HigherReconstruction.D5ActualAffine
end

import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionCoherenceRead
import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation

/-! Evaluate the same pushed Čech sheaf product on an arbitrary
base open W and express its actual projections in the cut-cover
section rings. The signed map is exactly the original differential
with every old face transported to the same cut's restriction.
This is ordinary cochain compatibility, not a derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechBaseCutCoordinates (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    (q : Intersection (nativeSameFFiniteAffineSize X) n) →
      Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W q.val) :=
  fun q => (nativeSameFFiniteCechBaseCutSectionIso f W q.val).hom.hom
    ((((nativeSameFActualModuleDirectImageFunctor f).map
      (nativeSameFFiniteStructureCechSheafProj X n q)).val.app (op W)).hom x)

private theorem nativeSameFCechCutFaceSubset {m n : ℕ}
    (q : Intersection m (n + 1)) (i : Face q.val) : (face q i).val ⊆ q.val := by
  change q.val.erase i.val ⊆ q.val
  exact Finset.erase_subset i.val q.val

theorem nativeSameFFiniteCechBaseCutCoordinates_delta (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    nativeSameFFiniteCechBaseCutCoordinates f W (n + 1)
      ((((nativeSameFActualModuleDirectImageFunctor f).map
        (nativeSameFFiniteStructureCechSheafDifferential X n)).val.app (op W)).hom x) =
      fun (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) =>
        ∑ i : Face q.val, sign q.val i.val •
          (nativeSameFFiniteCechBaseCutFaceSectionMap f W
            (nativeSameFCechCutFaceSubset (n := n) q (i : Face q.val))).hom
            (nativeSameFFiniteCechBaseCutCoordinates f W n x (face q (i : Face q.val))) := by
  funext q
  let Y := f ⁻¹ᵁ W
  let U := nativeSameFFiniteCechStructureSlotOpen X q.val
  let T := (U.ι ≫ f) ⁻¹ᵁ W
  let F := nativeSameFActualModuleDirectImageFunctor f
  let E := (nativeSameFFiniteCechBaseCutSectionIso f W q.val).hom.hom
  let D := F.map (nativeSameFFiniteStructureCechSheafDifferential X n)
  let z : Γ(U, T) := ((F.map (nativeSameFFiniteStructureCechSheafProj X (n + 1) q)).val.app
    (op W)).hom ((D.val.app (op W)).hom x)
  let u (i : Face q.val) := ((F.map (nativeSameFFiniteStructureCechSheafProj X n
    (face q i))).val.app (op W)).hom x
  let v (i : Face q.val) : Γ(U, T) :=
    ((F.map (nativeSameFFiniteCechStructureSlotRestriction X
      (Finset.erase_subset i.val q.val))).val.app (op W)).hom (u i)
  letI : CommRing (chartRing Y) := CommRingCat.commRing (X.presheaf.obj (op Y))
  letI (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
      Module (chartRing Y) (NativeSameFFiniteCechSheafSlotSections X Y s) :=
    ((nativeSameFFiniteCechStructureSlot X s).val.obj (op Y)).isModule
  have h := nativeSameFFiniteCechSheafSectionCoordinates_delta X Y n x q
  rw [delta_apply] at h
  change z = ∑ i : Face q.val, sign q.val i.val • v i at h
  change E z = _
  calc
    _ = E (∑ i : Face q.val, sign q.val i.val • v i) := congrArg (fun a => E a) h
    _ = ∑ i : Face q.val, E (sign q.val i.val • v i) := map_sum E _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : E (v i) =
          (nativeSameFFiniteCechBaseCutFaceSectionMap f W
            (nativeSameFCechCutFaceSubset (n := n) q (i : Face q.val))).hom
            (nativeSameFFiniteCechBaseCutCoordinates f W n x (face q (i : Face q.val))) :=
        nativeSameFFiniteCechBaseCutSectionIso_pushedFace_app f W
          (nativeSameFCechCutFaceSubset (n := n) q (i : Face q.val)) (u i)
      exact (map_zsmul E (sign q.val i.val) (v i)).trans
        (congrArg (fun z => sign q.val i.val • z) hi)

#print axioms nativeSameFFiniteCechBaseCutCoordinates
#print axioms nativeSameFFiniteCechBaseCutCoordinates_delta
end HigherReconstruction.D5ActualAffine
end

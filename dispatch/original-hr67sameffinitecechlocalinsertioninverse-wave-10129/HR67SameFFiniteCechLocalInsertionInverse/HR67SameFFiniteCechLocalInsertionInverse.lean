import HigherReconstruction.HR67SameFFiniteCechLocalInsertion
import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation

/-! The inverse of insertion of a chart containing W commutes with
restriction on the true evaluated original Čech slots. This is an
inverse only on the same local W, not a global contracting homotopy. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

local instance hereChartRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance hereSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

abbrev nativeSameFFiniteCechLocalRestrict
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    NativeSameFFiniteCechSheafSlotSections X W s →ₗ[chartRing W]
      NativeSameFFiniteCechSheafSlotSections X W t :=
  ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op W)).hom

theorem nativeSameFFiniteCechLocalRestrict_comp_apply
    {s t z : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) (b : t ⊆ z)
    (x : NativeSameFFiniteCechSheafSlotSections X W s) :
    nativeSameFFiniteCechLocalRestrict X W b (nativeSameFFiniteCechLocalRestrict X W a x) =
      nativeSameFFiniteCechLocalRestrict X W (a.trans b) x :=
  congrArg
    (fun q : nativeSameFFiniteCechStructureSlot X s ⟶ nativeSameFFiniteCechStructureSlot X z =>
      (q.val.app (op W)).hom x)
    (nativeSameFFiniteCechStructureSlotRestriction_comp X a b)

variable (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)

def nativeSameFFiniteCechLocalInsertionEquiv
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    NativeSameFFiniteCechSheafSlotSections X W s ≃ₗ[chartRing W]
      NativeSameFFiniteCechSheafSlotSections X W (insert e s) :=
  LinearEquiv.ofBijective (nativeSameFFiniteCechLocalRestrict X W (Finset.subset_insert e s))
    (nativeSameFFiniteCechStructureSlotRestriction_insert_app_bijective X W e he s)

theorem nativeSameFFiniteCechLocalInsertionInverse_natural
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (x : NativeSameFFiniteCechSheafSlotSections X W (insert e s)) :
    nativeSameFFiniteCechLocalRestrict X W a
        ((nativeSameFFiniteCechLocalInsertionEquiv X W e he s).symm x) =
      (nativeSameFFiniteCechLocalInsertionEquiv X W e he t).symm
        (nativeSameFFiniteCechLocalRestrict X W (Finset.insert_subset_insert e a) x) := by
  let E := nativeSameFFiniteCechLocalInsertionEquiv X W e he s
  let F := nativeSameFFiniteCechLocalInsertionEquiv X W e he t
  let b := Finset.insert_subset_insert e a
  apply F.injective
  rw [F.apply_symm_apply]
  calc
    _ = nativeSameFFiniteCechLocalRestrict X W (a.trans (Finset.subset_insert e t))
        (E.symm x) :=
      nativeSameFFiniteCechLocalRestrict_comp_apply X W a (Finset.subset_insert e t) (E.symm x)
    _ = nativeSameFFiniteCechLocalRestrict X W ((Finset.subset_insert e s).trans b)
        (E.symm x) := rfl
    _ = nativeSameFFiniteCechLocalRestrict X W b (E (E.symm x)) :=
      (nativeSameFFiniteCechLocalRestrict_comp_apply X W (Finset.subset_insert e s) b (E.symm x)).symm
    _ = _ := congrArg (fun z : NativeSameFFiniteCechSheafSlotSections X W (insert e s) =>
      nativeSameFFiniteCechLocalRestrict X W b z) (E.apply_symm_apply x)

#print axioms nativeSameFFiniteCechLocalRestrict_comp_apply
#print axioms nativeSameFFiniteCechLocalInsertionInverse_natural
end HigherReconstruction.D5ActualAffine
end

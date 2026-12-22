import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation
import HigherReconstruction.HR67SameFFiniteCechOrderedSign

/-! The original sheaf Čech differential on any W, in the strictly
increasing enumeration of every original slot. This is not only the
read on top sections or the ordered degree-one read: the same actual
evaluated restriction and its position sign are identified in every
degree. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

local instance localOrderedRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance localOrderedSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

theorem nativeSameFFiniteCechSheafSectionCoordinates_delta_ordered
    (n : ℕ) (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n))
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    nativeSameFFiniteCechSheafSectionCoordinates X W (n + 1)
        (((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom x) s =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        nativeSameFFiniteCechSheafSectionRestrictions X W s.val (s.val.orderIsoOfFin s.property j)
          (nativeSameFFiniteCechSheafSectionCoordinates X W n x (face s (s.val.orderIsoOfFin s.property j))) := by
  let e : Fin (n + 2) ≃ Face s.val := (s.val.orderIsoOfFin s.property).toEquiv
  let E := nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)
  let v := E.symm s
  have hs : E v = s := E.apply_symm_apply s
  have hz (j : Fin (n + 2)) : sign s.val (e j).val = (-1 : ℤ) ^ (j : ℕ) := by
    have h := nativeSameFFiniteCechOrderedIndex_sign X (n + 1) v j
    change sign (E v).val (e j).val = (-1 : ℤ) ^ (j : ℕ) at h
    rw [hs] at h
    exact h
  let x' := nativeSameFFiniteCechSheafSectionCoordinates X W n x
  let b : Face s.val → NativeSameFFiniteCechSheafSlotSections X W s.val := fun i =>
    sign s.val i.val • nativeSameFFiniteCechSheafSectionRestrictions X W s.val i (x' (face s i))
  calc
    _ = delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n x' s :=
      nativeSameFFiniteCechSheafSectionCoordinates_delta X W n x s
    _ = ∑ i : Face s.val, b i :=
      delta_apply (nativeSameFFiniteCechSheafSectionRestrictions X W) n x' s
    _ = ∑ j : Fin (n + 2), b (e j) :=
      (Fintype.sum_equiv e (fun j => b (e j)) b (fun _ => rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change sign s.val (e j).val •
          nativeSameFFiniteCechSheafSectionRestrictions X W s.val (e j) (x' (face s (e j))) =
        (-1 : ℤ) ^ (j : ℕ) •
          nativeSameFFiniteCechSheafSectionRestrictions X W s.val (e j) (x' (face s (e j)))
      rw [hz j]

#print axioms nativeSameFFiniteCechSheafSectionCoordinates_delta_ordered
end HigherReconstruction.D5ActualAffine
end

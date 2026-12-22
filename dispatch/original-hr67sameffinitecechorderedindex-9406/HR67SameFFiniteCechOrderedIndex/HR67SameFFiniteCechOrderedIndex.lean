import HigherReconstruction.HR67SameFFiniteAffineCechCover
import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.Data.Finset.Sort

/-! Strictly increasing tuples of the original finite affine indices give
exactly its existing Čech intersections. Removing a tuple position is the
original erase-face, not a restriction to a replacement cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

def nativeSameFFiniteCechOrderedIndexEquiv (X : Scheme.{u}) [CompactSpace X] (n : ℕ) :
    (Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X)) ≃
      Intersection (nativeSameFFiniteAffineSize X) n where
  toFun v := ⟨Finset.univ.image (fun j => v j), by
    rw [Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := s.val.orderEmbOfFin s.property
  left_inv v := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    change v j ∈ Finset.univ.image (fun i => v i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  right_inv s := by
    apply Subtype.ext
    ext j
    change j ∈ Finset.univ.image (fun i => s.val.orderEmbOfFin s.property i) ↔ j ∈ s.val
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro h
      let x : ↥s.val := ⟨j, h⟩
      let e := s.val.orderIsoOfFin s.property
      refine Finset.mem_image.mpr ⟨e.symm x, Finset.mem_univ _, ?_⟩
      exact congrArg (fun y : ↥s.val => y.val) (e.apply_symm_apply x)

def nativeSameFFiniteCechOrderedFace (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (v : Fin (n + 2) ↪o Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2)) :
    Face ((nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)) v).val := by
  refine ⟨v j, ?_⟩
  change v j ∈ Finset.univ.image (fun i => v i)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem nativeSameFFiniteCechOrderedIndex_face (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (v : Fin (n + 2) ↪o Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2)) :
    face ((nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)) v)
        (nativeSameFFiniteCechOrderedFace X n v j) =
      (nativeSameFFiniteCechOrderedIndexEquiv X n) ((Fin.succAboveOrderEmb j).trans v) := by
  apply Subtype.ext
  change (Finset.univ.image (fun k => v k)).erase (v j) =
    Finset.univ.image (fun k : Fin (n + 1) => v (j.succAbove k))
  ext i
  constructor
  · intro h
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    have hk : k ≠ j := fun e => hn (congrArg (fun l => v l) e)
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, congrArg (fun t => v t) hl⟩
  · intro h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_erase.mpr
      ⟨fun e => Fin.succAbove_ne j k (v.injective e),
        Finset.mem_image.mpr ⟨j.succAbove k, Finset.mem_univ _, rfl⟩⟩

#print axioms nativeSameFFiniteCechOrderedIndexEquiv
#print axioms nativeSameFFiniteCechOrderedFace
#print axioms nativeSameFFiniteCechOrderedIndex_face
end HigherReconstruction.D5ActualAffine
end

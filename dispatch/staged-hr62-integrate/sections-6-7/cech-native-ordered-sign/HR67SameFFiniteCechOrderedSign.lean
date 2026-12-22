import HigherReconstruction.HR67SameFFiniteCechOrderedIndex
import Mathlib.Order.Interval.Finset.Fin

/-! The sign on the same native finite-Čech slot is the position sign
of its strictly increasing tuple. This compares the actual archived
Finset sign; it does not assert the alternating/full comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

theorem nativeSameFFiniteCechOrderedIndex_sign (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (v : Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 1)) :
    sign ((nativeSameFFiniteCechOrderedIndexEquiv X n) v).val (v j) =
      (-1 : ℤ) ^ (j : ℕ) := by
  have h :
      (Finset.univ.image (fun i => v i)).filter (fun k => k < v j) =
        (Finset.Iio j).image (fun i => v i) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr (v.strictMono.lt_iff_lt.mp hl), rfl⟩
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, v.strictMono (Finset.mem_Iio.mp hi)⟩
  change (-1 : ℤ) ^ ((Finset.univ.image (fun i => v i)).filter (fun k => k < v j)).card =
    (-1 : ℤ) ^ (j : ℕ)
  rw [h, Finset.card_image_of_injective _ v.injective, Fin.card_Iio]

#print axioms nativeSameFFiniteCechOrderedIndex_sign
end HigherReconstruction.D5ActualAffine
end

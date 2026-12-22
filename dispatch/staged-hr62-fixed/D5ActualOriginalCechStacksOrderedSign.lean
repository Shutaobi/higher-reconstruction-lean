import D5ActualOriginalCechStacksOrderedIndex
import Mathlib.Order.Interval.Finset.Fin

/-! The integer sign in the literal Finset differential is precisely
the position sign of the increasing tuple (without a sign twist). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

theorem nativeCechStacksOrderedIndex_sign {m n : ℕ} (s : Intersection m n) (k : Fin (n + 1)) :
    sign s.val (nativeCechStacksFace s k).val = (-1 : ℤ) ^ (k : ℕ) := by
  let e := s.val.orderEmbOfFin s.property
  have he : (Finset.Iio k).map e.toEmbedding = s.val.filter (fun i => i < e k) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem _ _ j, e.lt_iff_lt.mpr (Finset.mem_Iio.mp hj)⟩
    · intro hi
      obtain ⟨hi, hk⟩ := Finset.mem_filter.mp hi
      let q := s.val.orderIsoOfFin s.property
      let j := q.symm ⟨i, hi⟩
      have hj : e j = i := congrArg (fun x : Face s.val => x.val) (q.apply_symm_apply ⟨i, hi⟩)
      have hlt : e j < e k := hj.symm ▸ hk
      exact Finset.mem_map.mpr ⟨j, Finset.mem_Iio.mpr (e.lt_iff_lt.mp hlt), hj⟩
  change (-1 : ℤ) ^ (s.val.filter (fun i => i < e k)).card = (-1 : ℤ) ^ (k : ℕ)
  rw [← he, Finset.card_map, Fin.card_Iio]

#print axioms nativeCechStacksOrderedIndex_sign
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end

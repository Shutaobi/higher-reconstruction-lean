import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! The literal finite-subset Čech cochains use the usual strictly
increasing tuples. A face erases exactly one position, and its sign
is precisely minus one to that position. This checks the indexing
readback needed before applying the ordered Čech comparison. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

def actualOrderedCechIndexEquiv (m n : ℕ) :
    Intersection m n ≃ (Fin (n+1) ↪o Fin m) where
  toFun s := s.val.orderEmbOfFin s.property
  invFun e := ⟨Finset.univ.map e.toEmbedding, by simp⟩
  left_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property)
  right_inv e := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem actualOrderedCechFace_enumeration {m n : ℕ}
    (s : Intersection m (n+1)) (i : Fin (n+2)) :
    let e := s.val.orderEmbOfFin s.property
    let v : Face s.val := ⟨e i, Finset.orderEmbOfFin_mem s.val s.property i⟩
    actualOrderedCechIndexEquiv m n (face s v) = (Fin.succAboveOrderEmb i).trans e := by
  let e := s.val.orderEmbOfFin s.property
  let v : Face s.val := ⟨e i, Finset.orderEmbOfFin_mem s.val s.property i⟩
  change (face s v).val.orderEmbOfFin (face s v).property = (Fin.succAboveOrderEmb i).trans e
  symm
  apply Finset.orderEmbOfFin_unique'
  intro k
  change e (i.succAbove k) ∈ s.val.erase (e i)
  exact Finset.mem_erase.mpr
    ⟨fun h => Fin.succAbove_ne i k (e.injective h), Finset.orderEmbOfFin_mem s.val s.property _⟩

theorem actualOrderedCechFace_sign {m n : ℕ}
    (s : Intersection m n) (i : Fin (n+1)) :
    sign s.val (s.val.orderEmbOfFin s.property i) = (-1 : ℤ) ^ i.val := by
  let e := s.val.orderEmbOfFin s.property
  have pre : s.val.filter (fun j => j < e i) = (Finset.Iio i).map e.toEmbedding := by
    ext j
    constructor
    · intro hj
      have h := Finset.mem_filter.mp hj
      have jRange : j ∈ Set.range e := by
        change j ∈ Set.range (s.val.orderEmbOfFin s.property)
        rw [Finset.range_orderEmbOfFin]
        exact h.1
      obtain ⟨k,rfl⟩ := jRange
      exact Finset.mem_map.mpr ⟨k,Finset.mem_Iio.mpr (e.lt_iff_lt.mp h.2),rfl⟩
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s.val s.property k,
        e.strictMono (Finset.mem_Iio.mp hk)⟩
  change (-1 : ℤ) ^ (s.val.filter (fun j => j < e i)).card = _
  rw [pre, Finset.card_map, Fin.card_Iio]

#print axioms actualOrderedCechIndexEquiv
#print axioms actualOrderedCechFace_enumeration
#print axioms actualOrderedCechFace_sign
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end

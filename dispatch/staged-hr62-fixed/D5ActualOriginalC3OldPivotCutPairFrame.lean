import D5ActualOriginalC3OldPivotCutRegular

/-! The exact rank-two local frame for the pullback extension
O ×_{O_D} O on the old V₂ chart: (q₂−2,0) and (p₂,1).
The condition uses the literal divisor quotient. No split of the
global sheaf extension or derived identification is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalC3OldPivotCutIdeal : Ideal (EAt K (2 : Fin 5)) :=
  Ideal.span {originalC3OldPivotCutMark K}

theorem originalC3OldPivotCut_pair_frame (x y : EAt K (2 : Fin 5)) :
    Ideal.Quotient.mk (OriginalC3OldPivotCutIdeal K) x =
      Ideal.Quotient.mk (OriginalC3OldPivotCutIdeal K) (pAt K 2) *
        Ideal.Quotient.mk (OriginalC3OldPivotCutIdeal K) y ↔
      ∃! a : EAt K (2 : Fin 5), x = originalC3OldPivotCutMark K * a + pAt K 2 * y := by
  let w := originalC3OldPivotCutMark K
  let p := pAt K (2 : Fin 5)
  let m := Ideal.Quotient.mk (OriginalC3OldPivotCutIdeal K)
  change m x = m p * m y ↔ ∃! a, x = w * a + p * y
  rw [← map_mul m p y]
  constructor
  · intro h
    have hz : m (x - p * y) = 0 := by rw [map_sub, h, sub_self]
    have hm : x - p * y ∈ OriginalC3OldPivotCutIdeal K := Ideal.Quotient.eq_zero_iff_mem.mp hz
    change x - p * y ∈ Ideal.span {w} at hm
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
    have hx : x = w * a + p * y := sub_eq_iff_eq_add.mp ha
    refine ⟨a, hx, ?_⟩
    intro a' ha'
    apply originalC3OldPivotCutMark_mul_left_injective K
    exact add_right_cancel (ha'.symm.trans hx)
  · rintro ⟨a, ha, _⟩
    have hw : m w = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    calc
      m x = m (w * a + p * y) := congrArg m ha
      _ = m (p * y) := by rw [map_add, map_mul m w, hw, zero_mul, zero_add]

#print axioms originalC3OldPivotCut_pair_frame
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end

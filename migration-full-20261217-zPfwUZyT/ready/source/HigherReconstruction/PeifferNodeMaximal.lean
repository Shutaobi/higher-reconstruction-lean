import HigherReconstruction.PeifferNodeTangents

/-! # Maximality of the omitted axis among all formally contact-equivalent presentations -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalSeriesPartial FormalShiftDerivatives FormalCoordinateErasure
universe u
variable {k : Type u} [Field k] [CharZero k]
variable (e : Series k ≃ₐ[k] Series k)

theorem rank_one {u g : Series k} {U : Finset (Axes k)}
    (hu : IsUnit u) (rel : e (quad k) = u*g) (om : erase U g = g) (f : Series k) :
    ∃ c : k, ∀ i ∈ U, constantCoeff (field e i f) =
      c * constantCoeff (field e i (X (s k))) := by
  obtain ⟨b,hb⟩ := DiagonalMixed.exists_splitting (f - C (constantCoeff f)) (by simp)
  refine ⟨constantCoeff (b (s k)), ?_⟩
  intro i hi
  obtain ⟨a,t,v⟩ := transverse e i (logarithmic e i hu rel om hi)
  have h := congrArg (fun x => constantCoeff (field e i x)) hb
  unfold DiagonalMixed.Splits at hb
  change constantCoeff (field e i (∑ j, X j * b j)) =
    constantCoeff (field e i (f-C (constantCoeff f))) at h
  rw [map_sub,field_C,sub_zero,map_sum,map_sum] at h
  rw [←h,Finset.sum_eq_single (s k)]
  · simp [field_mul]
  · intro j _ ne
    have d : constantCoeff (field e i (X j)) = 0 := by
      rcases j with _|(_|(_|⟨⟨⟩⟩))
      · exact v
      · exact a
      · exact t
      · exact False.elim (ne rfl)
    simp [field_mul,d]
  · simp

theorem maximal : Characteristic.Flow.Maximal (omitted k) (quad k) := by
  refine ⟨by simp [quad,omitted,y,sq,s,z], ?_⟩
  intro e u g U hu rel om
  rw [omitted,Finset.card_singleton,Finset.card_le_one]
  intro i hi j hj
  by_contra ne
  obtain ⟨c,hc⟩ := rank_one e hu rel om (e.symm (X i))
  obtain ⟨d,hd⟩ := rank_one e hu rel om (e.symm (X j))
  have a := hc i hi
  have t := hc j hj
  have v := hd j hj
  simp [field_X,Ne.symm ne] at a t v
  rcases t with h|h
  · simp [h] at a
  · simp [h] at v

omit [CharZero k] in
theorem quadratic : quad k ∈ (IsLocalRing.maximalIdeal (Series k))^2 := by
  have xm (i : Axes k) : X i ∈ IsLocalRing.maximalIdeal (Series k) := by
    change ¬ IsUnit _
    simp [MvPowerSeries.isUnit_iff_constantCoeff]
  rw [pow_two]
  exact Submodule.add_mem _ (Ideal.mul_mem_mul (xm _) (xm _)) (Ideal.mul_mem_mul (xm _) (xm _))

#print axioms rank_one
#print axioms maximal
#print axioms quadratic
end HigherReconstruction.ResidueDual.Node.Chart


import HigherReconstruction.PeifferNodeFlagImage
import HigherReconstruction.PeifferNodeFlagProjection

/-! # Dropping genuine tangent directions before passage to the quotient -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries PrimeGrowth FormalSeriesPartial
universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {F : MvPowerSeries I k} {G : MvPowerSeries J k}

omit [Fintype I] in
theorem axis_survives (a : F ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2)
    (i : I) : Ideal.Quotient.mk (Ideal.span {F}) (X i) ≠ 0 := by
  classical
  intro h
  have t := Ideal.Quotient.eq_zero_iff_mem.mp h
  have l : Ideal.span {F} ≤ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr a)
  have s := DiagonalOrdinary.vanishes_linear (l t) i
  rw [bump,coeff_X,if_pos rfl] at s
  exact one_ne_zero s

theorem drop_quotient (f : J ↪ I)
    (a : F ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2)
    (g : dropMap k f F ∈ Ideal.span {G}) {i : I} (hi : ∀ j, f j ≠ i) :
    Drops (TargetRing F) (TargetRing G) := by
  let π := (Ideal.Quotient.mk (Ideal.span {G})).comp (dropMap k f).toRingHom
  have h : ∀ x ∈ Ideal.span {F}, π x = 0 := by
    change Ideal.span {F} ≤ RingHom.ker π
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g
  refine ⟨Ideal.Quotient.lift _ π h,?_,_,axis_survives a i,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := drop_surj k f y
    exact ⟨Ideal.Quotient.mk (Ideal.span {F}) z,rfl⟩
  · change Ideal.Quotient.mk (Ideal.span {G}) (dropMap k f (X i)) = 0
    rw [erase_var k f _ hi,map_zero]

#print axioms axis_survives
#print axioms drop_quotient
end HigherReconstruction.ResidueDual.Node.Chart


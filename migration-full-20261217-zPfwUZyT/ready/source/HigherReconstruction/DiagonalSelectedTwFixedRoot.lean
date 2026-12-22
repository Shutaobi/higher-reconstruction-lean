import HigherReconstruction.DiagonalSelectedTwFixedLift
/-!
# The scalar correcting the lifted potential at the fixed quotient
We use a unit-valued square root, essential for the negative
cohomological degrees in the dg comparison.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
open MvPowerSeries FormalDiagonalHessian IsLocalRing BRTV HHPrimitive
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} (s : Fibre k R F) (t : Fibre k R G)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

structure Lift (s : Fibre k R F) (t : Fibre k R G) where
  α : P k I ≃ₐ[k] P k J
  u : (P k J)ˣ
  commute : ∀ x, t.π (α x) = s.π x
  square : (u : P k J)^2 * α F = G

theorem multiplier (e : P k I ≃ₐ[k] P k J) (he : ∀ x, t.π (e x) = s.π x)
    (nz : G ≠ 0) :
    ∃ a : P k J, IsUnit a ∧ a * e F = G := by
  have a₀ : e.symm G ∈ Ideal.span {F} := by
    rw [← s.eq_zero,← he,AlgEquiv.apply_symm_apply,t.kill]
  have b₀ : e F ∈ Ideal.span {G} := by
    rw [← t.eq_zero,he,s.kill]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp a₀
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp b₀
  have q : e a * e F = G := by rw [← map_mul,ha,AlgEquiv.apply_symm_apply]
  have r : e a * b = 1 := by
    apply mul_right_cancel₀ nz
    rw [mul_assoc,hb,q,one_mul]
  exact ⟨e a,isUnit_of_mul_eq_one _ _ r,q⟩

variable [CharZero k] [Fintype I] [Fintype J]
theorem make (root : Block.RootCondition k)
    (h : F ∈ maximalIdeal (P k I)^2) (g : G ∈ maximalIdeal (P k J)^2) (nz : G ≠ 0) :
    Nonempty (Lift s t) := by
  obtain ⟨e,he⟩ := lift_equiv s t h g
  obtain ⟨a,u,q⟩ := multiplier s t e he nz
  obtain ⟨v,hv⟩ := sqrt_unit root a u
  exact ⟨e,v,he,by rw [hv,q]⟩

#print axioms multiplier
#print axioms make
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient
end

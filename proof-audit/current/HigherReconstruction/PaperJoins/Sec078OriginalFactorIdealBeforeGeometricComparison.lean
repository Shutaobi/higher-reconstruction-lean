import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma

set_option autoImplicit false
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark

/-- Two-sidedness of the actual original factor ideal, before any VdB comparison.
No idempotence is needed. -/
theorem originalFactorIdeal_isTwoSided78 {S : Type*} [Ring S] (e : S) :
    (originalFactorIdeal78 e).IsTwoSided := by
  constructor
  intro a t ha
  change a ∈ Submodule.span S (Set.range (fun xy : S × S => xy.1 * e * xy.2)) at ha
  refine Submodule.span_induction (p := fun x _ => x * t ∈ originalFactorIdeal78 e)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact Ideal.subset_span ⟨(x, y * t), (mul_assoc (x * e) y t).symm⟩
  · change (0 : S) * t ∈ originalFactorIdeal78 e
    rw [zero_mul]
    exact (originalFactorIdeal78 e).zero_mem
  · intro x y _ _ hx hy
    change (x + y) * t ∈ originalFactorIdeal78 e
    rw [add_mul]
    exact (originalFactorIdeal78 e).add_mem hx hy
  · intro r x _ hx
    change (r * x) * t ∈ originalFactorIdeal78 e
    rw [mul_assoc]
    exact (originalFactorIdeal78 e).mul_mem_left r hx

#print axioms originalFactorIdeal_isTwoSided78

end HigherReconstruction.D5ActualAffine.OriginalCurveMark

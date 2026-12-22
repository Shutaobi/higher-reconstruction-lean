import HigherReconstruction.JHBase
import HigherReconstruction.D5GeoPrimeChains

/-! A chosen transverse equation gives a nonzerodivisor in the same
four-variable quotient used by the one-curve argument. This consumes the
literal prime ambient cut and the nonzero restriction of the original
equation. It does not construct a cDV section or assume normality of R. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open D5Contact.Formal.Geometry ResidueDual.Node.Chart
variable {k I R : Type} [Field k] [CommRing R] [Algebra k R]
local notation "S₄" => MvPowerSeries I k

/-- The image of the chosen t acts injectively on the original R,
not merely on a separately presented model of the section. -/
theorem originalTransverseSection_mul_injective (E : Equation k I R) (t : S₄)
    (ht : t ≠ 0) (hp : (Ideal.span ({t} : Set S₄)).IsPrime)
    (hF : E.F ∉ Ideal.span ({t} : Set S₄)) :
    Function.Injective (fun x : R => π E t * x) := by
  have h₀ : Height.NZ (⊥ : Ideal S₄) t := by
    intro x hx
    exact (mul_eq_zero.mp (show t * x = 0 from hx)).resolve_left ht
  have h₁ : Height.NZ (Height.addOne (⊥ : Ideal S₄) t) E.F := by
    rw [Height.addOne, bot_sup_eq]
    exact Height.NZ.prime hp hF
  have hcut : Height.NZ (Ideal.span ({E.F} : Set S₄)) t := by
    have h := Height.interchange h₀ h₁
    rwa [Height.addOne, bot_sup_eq] at h
  intro x y hxy
  change π E t * x = π E t * y at hxy
  obtain ⟨u,rfl⟩ := onto E x
  obtain ⟨v,rfl⟩ := onto E y
  have h : t * (u - v) ∈ Ideal.span ({E.F} : Set S₄) := by
    rw [← kernel E, RingHom.mem_ker]
    change π E (t * (u - v)) = 0
    rw [map_mul,map_sub,mul_sub,hxy,sub_self]
  have h' := hcut (u - v) h
  rw [← kernel E, RingHom.mem_ker] at h'
  change π E (u - v) = 0 at h'
  exact sub_eq_zero.mp ((map_sub (π E) u v).symm.trans h')

#print axioms originalTransverseSection_mul_injective
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end

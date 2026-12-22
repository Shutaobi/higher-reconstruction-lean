import HigherReconstruction.PeifferStableMap

/-! # Stable comparison at the actual h-adjoined endpoint

This specializes the block formulas to e=proj_T; no scalar projection,
quotient relation or stable algebra identification is supplied.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

namespace Corner
variable (D : Corner T M) (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

abbrev read : Module.End T M →ₐ[k] D.A k := (D.data k).words.fragment.q

theorem laws : BalancedModel.QuotientBy (D.read k) D.e := (D.data k).words.quotientBy

end Corner
namespace Standard
variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

def actual : Stable T M ≃ₐ[k] (C T M).A k :=
  iso ((C T M).read k) ((C T M).laws k)

theorem actual_mk (z : Module.End T M) :
    actual k (Ideal.Quotient.mk (freeIdeal T M) z) = (C T M).read k (push z) :=
  iso_mk _ ((C T M).laws k) z

theorem actual_inv (z : Module.End T (T × M)) :
    (actual k).symm ((C T M).read k z) = Ideal.Quotient.mk (freeIdeal T M) (clip z) :=
  iso_inv _ ((C T M).laws k) z

theorem actual_zero (z : Module.End T M) :
    (C T M).read k (push z) = 0 ↔ ViaFree z :=
  kernel_iff _ ((C T M).laws k) z

#print axioms actual
#print axioms actual_inv
#print axioms actual_zero
end Standard
end HigherReconstruction.FiniteQuotient


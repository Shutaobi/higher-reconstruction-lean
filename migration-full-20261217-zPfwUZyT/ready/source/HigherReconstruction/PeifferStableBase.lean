import HigherReconstruction.PeifferStable

/-! # Both scalar actions on the stable-algebra comparison -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]


namespace Corner
variable (D : Corner T M) (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

theorem read_smul (c : T) (v : Module.End T M) :
    D.read k (c • v) = c • D.read k v :=
  map_smul (Ideal.Quotient.mkₐ T (D.data k).words.fragment.boundaries) c v
end Corner

namespace Standard
theorem push_smul (a : T) (z : Module.End T M) :
    push (a • z) = a • push z := by
  apply LinearMap.ext; rintro ⟨t,x⟩; apply Prod.ext
  · exact (smul_zero a : a • (0:T) = 0).symm
  · rfl

variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

theorem actual_smul (a : T) (x : Stable T M) :
    actual k (a • x) = a • actual k x := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  change actual k (Ideal.Quotient.mk (freeIdeal T M) (a • z)) = _
  rw [actual_mk,actual_mk,push_smul,Corner.read_smul]

def actualBase : Stable T M ≃ₐ[T] (C T M).A k where
  toRingEquiv := (actual k).toRingEquiv
  commutes' a := by
    change actual k (algebraMap T (Stable T M) a) = _
    rw [Algebra.algebraMap_eq_smul_one,actual_smul,map_one,← Algebra.algebraMap_eq_smul_one]

#print axioms actual_smul
#print axioms actualBase
end Standard
end HigherReconstruction.FiniteQuotient


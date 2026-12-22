import HigherReconstruction.PeifferLocalFree
import HigherReconstruction.PeifferChooseParameter
import HigherReconstruction.PeifferAdjoin

/-! # The forbidden locus of the actual quotient by the free summand

Outside the nonfree locus, the image of the scalar map contains a
scalar not in the prime whose image in H⁰ vanishes. Neither the
description of H⁰ nor a map killing the idempotent is a hypothesis.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open IsLocalRing ResidueDual.Series
universe u
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]

/-- A specified free summand of rank one. -/
structure Corner (T G : Type u) [CommRing T] [AddCommGroup G] [Module T G] where
  p : G →ₗ[T] T
  j : T →ₗ[T] G
  split : ∀ x, p (j x) = x

namespace Corner
variable (C : Corner T G)

def e : Module.End T G := C.j.comp C.p

theorem e_apply (x : G) : C.e x = C.j (C.p x) := rfl

theorem e_idem : C.e * C.e = C.e := by
  ext x
  change C.j (C.p (C.j (C.p x))) = _
  rw [C.split]
  rfl

variable (k : Type u) [Field k] [Algebra k T] [Module k G] [IsScalarTower k T G]

def data : HAdjoin.Data k (Module.End T G) := ⟨⟨C.e,C.e_idem⟩⟩

abbrev A := (C.data k).words.fragment.H0

theorem q_e : (C.data k).words.fragment.q C.e = 0 :=
  (C.data k).words.quotientBy.kills

theorem factor_killed {a : T} (h : Factors T G a) :
    a ∈ supportIdeal T (C.A k) := by
  obtain ⟨ι,hι,f,w,eq⟩ := h
  let l : ι → Module.End T G := fun i => C.p.smulRight (w i)
  let r : ι → Module.End T G := fun i => C.j.comp (f i)
  have mul : algebraMap T (Module.End T G) a = ∑ i, l i * C.e * r i := by
    ext x
    rw [Module.algebraMap_end_apply,LinearMap.sum_apply,← eq]
    apply Finset.sum_congr rfl
    intro i _
    change _ = C.p (C.j (C.p (C.j (f i x)))) • w i
    rw [C.split,C.split]
  let q := (C.data k).words.fragment.q
  change q (algebraMap T (Module.End T G) a) = 0
  rw [mul,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul,map_mul,C.q_e k,mul_zero,zero_mul]

theorem tower : IsScalarTower k T (C.A k) := inferInstance

theorem finite [IsNoetherianRing T] [Module.Finite T G] : Module.Finite T (C.A k) := by
  haveI : Module.Finite T (Module.End T G) := inferInstance
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ T (C.data k).words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T (C.data k).words.fragment.boundaries)

theorem avoided [IsDomain T] [Module.Finite T G] (P : Ideal T) [P.IsPrime]
    [Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl G)] :
    ¬ supportIdeal T (C.A k) ≤ P := by
  obtain ⟨a,h⟩ := free_factor P.primeCompl (Localization P.primeCompl)
    (LocalizedModule.mkLinearMap P.primeCompl G)
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  exact fun le => a.property (le (C.factor_killed k h))

#print axioms avoided
#print axioms finite
end Corner
end HigherReconstruction.FiniteQuotient


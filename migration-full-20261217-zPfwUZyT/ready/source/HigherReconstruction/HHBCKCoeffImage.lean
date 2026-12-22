import HigherReconstruction.PeifferChooseParameter
import HigherReconstruction.D5GeoAdicCriteria
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! §5.3, lines 2315–18. Identify the coefficient ring as the actual
central image of the base, not as the entire centre of A. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.CoeffImage
open ResidueDual.Series IsLocalRing D5Contact.Formal.Geometry
universe u
variable (T A : Type u) [CommRing T] [Ring A] [Algebra T A]

abbrev Base := T ⧸ supportIdeal T A

def embed : Base T A →+* A :=
  Ideal.Quotient.lift (supportIdeal T A) (algebraMap T A) (fun _ h => h)

theorem injective : Function.Injective (embed T A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem image (x : A) :
    (∃ y, embed T A y = x) ↔ ∃ t, algebraMap T A t = x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨Ideal.Quotient.mk _ t,rfl⟩

theorem central (y : Base T A) (x : A) : embed T A y * x = x * embed T A y := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Algebra.commutes t x

def act : Algebra (Base T A) A := (embed T A).toAlgebra' (central T A)

theorem tower :
    letI := act T A
    IsScalarTower T (Base T A) A := by
  letI := act T A
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finite [Module.Finite T A] :
    letI := act T A
    Module.Finite (Base T A) A := by
  letI := act T A
  letI := tower T A
  exact Module.Finite.of_restrictScalars_finite T _ _

theorem noetherian [IsNoetherianRing T] : IsNoetherianRing (Base T A) :=
  isNoetherianRing_of_surjective T _ (Ideal.Quotient.mk (supportIdeal T A)) Ideal.Quotient.mk_surjective

variable [IsLocalRing T] [Nontrivial A]

theorem localBase : IsLocalRing (Base T A) := by
  letI := (embed T A).domain_nontrivial
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (supportIdeal T A)) Ideal.Quotient.mk_surjective

theorem maximal :
    letI := localBase T A
    (maximalIdeal T).map (Ideal.Quotient.mk (supportIdeal T A)) = maximalIdeal (Base T A) := by
  letI := localBase T A
  let q := Ideal.Quotient.mk (supportIdeal T A)
  have onto : Function.Surjective q := Ideal.Quotient.mk_surjective
  have e : (maximalIdeal (Base T A)).comap q = maximalIdeal T :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q onto)
  rw [← e]
  exact Ideal.map_comap_of_surjective q onto _

theorem residue (k : Type u) [Field k] [Algebra k T]
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    letI := localBase T A
    Function.Surjective (algebraMap k (Base T A ⧸ maximalIdeal (Base T A))) := by
  letI := localBase T A
  intro z
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨x,hx⟩ := res (Ideal.Quotient.mk (maximalIdeal T) t)
  change Ideal.Quotient.mk (maximalIdeal T) (algebraMap k T x) = _ at hx
  refine ⟨x,?_⟩
  let q := Ideal.Quotient.mk (supportIdeal T A)
  change Ideal.Quotient.mk (maximalIdeal (Base T A)) (q (algebraMap k T x)) = _
  apply Ideal.Quotient.eq.mpr
  change q (algebraMap k T x) - q t ∈ _
  rw [← map_sub,← maximal T A]
  exact Ideal.mem_map_of_mem q (Ideal.Quotient.eq.mp hx)

theorem complete [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T] :
    letI := localBase T A
    IsAdicComplete (maximalIdeal (Base T A)) (Base T A) := by
  letI := localBase T A
  letI := noetherian T A
  refine { toIsHausdorff := inferInstance, toIsPrecomplete := ?_ }
  rw [← maximal T A]
  exact Jets.precomplete_quotient _ Ideal.Quotient.mk_surjective

omit [IsLocalRing T] [Nontrivial A] in
theorem field_tower (k : Type u) [Field k] [Algebra k T] [Algebra k A] [IsScalarTower k T A] :
    letI := act T A
    IsScalarTower k (Base T A) A := by
  letI := act T A
  exact IsScalarTower.of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply k T A x

omit [IsLocalRing T] [Nontrivial A] in
theorem scalar_finite [Module.Finite T A] (N : Type u) [AddCommGroup N]
    [Module A N] [Module.Finite A N] :
    letI := Module.compHom N (embed T A)
    Module.Finite (Base T A) N := by
  letI := act T A
  letI := finite T A
  letI := Module.compHom N (embed T A)
  letI : IsScalarTower (Base T A) A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.trans A N

#print axioms injective
#print axioms image
#print axioms central
#print axioms tower
#print axioms finite
#print axioms noetherian
#print axioms localBase
#print axioms maximal
#print axioms residue
#print axioms complete
#print axioms field_tower
#print axioms scalar_finite
end HigherReconstruction.PeifferBar.Adjoined.CoeffImage
end

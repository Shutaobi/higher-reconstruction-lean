import HigherReconstruction.NBLocalize
import HigherReconstruction.NBPrime
import HigherReconstruction.NBFinite

/-!
# For the actual h-adjunction, support is exactly non-freeness
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]
  (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

theorem scalar_factor {a : T} (h : a ∈ supportIdeal T ((C T M).A k)) :
    Factors T M a := by
  let e := algebraMap T (Module.End T (T × M)) a
  have hz : (C T M).read k e = 0 := h
  obtain ⟨ι,f,g,v,hg⟩ := kernel_through _ ((C T M).laws k) e hz
  exact ⟨ι,f,g,v,hg⟩

variable [IsNoetherianRing T] [IsDomain T] [Module.Finite T M]

theorem support_iff (P : Ideal T) [P.IsPrime] :
    supportIdeal T ((C T M).A k) ≤ P ↔
    ¬ Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl M) := by
  constructor
  · intro le h
    haveI : Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl (T × M)) :=
      Module.Free.of_equiv (directEquiv M P.primeCompl).symm
    exact (C T M).avoided k P le
  · intro h a ha
    by_contra n
    letI := localPrime P (Localization P.primeCompl)
    exact h (localize_factor P.primeCompl (Localization P.primeCompl)
      (LocalizedModule.mkLinearMap P.primeCompl M) ⟨a,n⟩ (scalar_factor k ha))

variable [IsLocalRing T]

theorem finite_free (h : Module.Finite k ((C T M).A k)) :
    FreeOff M {maximalIdeal T} := by
  intro P hp n
  by_contra s
  exact n (finite_closed k ((C T M).A k) P ((support_iff k P).mpr s))

theorem finite_iff
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Module.Finite k ((C T M).A k) ↔ FreeOff M {maximalIdeal T} :=
  ⟨finite_free k,isolated_finite k res⟩

#print axioms scalar_factor
#print axioms support_iff
#print axioms finite_iff
end HigherReconstruction.FiniteQuotient.Recognition

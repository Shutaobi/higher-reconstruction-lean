import HigherReconstruction.HVFactor
import HigherReconstruction.HTLocus

/-!
# Locus of the chosen geometric module without a freeness assumption
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open Singular Formal.V
open scoped Classical
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000



variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]

open Local Section
theorem escaping (q : Ideal (BaseRing c)) [h : q.IsPrime] (n : q ∉ Local.Locus c) :
    ∃ i : Formal.V, Ideal.Quotient.mk (Local.equation c) (deriv i (H_c c)) ∉ q := by
  by_contra! all
  have hs : Zariski.smooth c q := (Local.smooth_iff_regular c q).mpr
    (by by_contra bad;exact n ⟨h,bad⟩)
  apply hs
  rw [absolute,relative,sup_le_iff,Ideal.span_le,Ideal.span_le]
  constructor
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact Local.upstairs_le c q (Ideal.subset_span (by simp))
    · exact all x
    · exact all y
    · exact all z
  · rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact all t

variable [IsDomain (BaseRing c)]

namespace Model
variable [Module (S K) M] [IsScalarTower (S K) (BaseRing c) M] (U : Model c M)

include U in
theorem free_off : FreeOff M (Local.Locus c) := by
  intro q h n
  obtain ⟨i,hi⟩ := escaping q n
  letI := localPrime q (Localization q.primeCompl)
  exact localize_factor q.primeCompl (Localization q.primeCompl)
    (LocalizedModule.mkLinearMap q.primeCompl M) ⟨_,hi⟩ (U.factors i)

def locus : FiniteQuotient.Locus (BaseRing c) M :=
  ⟨Local.Locus c,Local.locus_dimension c,U.free_off⟩

#print axioms free_off
#print axioms locus
end Model

def locus (result : Result c M) : FiniteQuotient.Locus (BaseRing c) M := by
  letI : Module (S K) M := Module.compHom M (algebraMap (S K) (BaseRing c))
  letI : IsScalarTower (S K) (BaseRing c) M := by
    constructor
    intro r s m
    rw [← IsScalarTower.algebraMap_smul (BaseRing c) r s,smul_eq_mul,mul_smul]
    rfl
  exact (Classical.choice (factor result)).locus

#print axioms escaping
#print axioms locus

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction


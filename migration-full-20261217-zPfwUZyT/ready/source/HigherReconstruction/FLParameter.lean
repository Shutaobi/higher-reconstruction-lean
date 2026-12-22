import HigherReconstruction.FLActual
import HigherReconstruction.FLLow

/-!
# A genuine regular parameter criterion for the D₅ formal disk
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]

theorem parameter {n : ℕ} (h : Parameters S (n+1))
    (p : Ideal S) (f : S) (hp : p.IsPrime) (hf : f ∈ p)
    (hn : ¬ At p (p^2) f) (lo : ¬Two (Ideal.span {f}) p) :
    LowRegular (Ideal.span {f}) p := by
  letI := localPrime p (loc p)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc p) p.primeCompl_le_nonZeroDivisors
  letI := noeth p.primeCompl
  have hx := (contracted p f).mpr hf
  have h₂ := mt (square p f).mp hn
  have ne : into p f ≠ 0 := fun e => h₂ (by rw [e];exact Ideal.zero_mem _)
  have hr : Function.Injective (fun y => into p f * y) := fun _ _ e => mul_left_cancel₀ ne e
  letI := quotient_local hx
  letI := isNoetherianRing_of_surjective _ _ _ (hyperplane hr).onto
  have hd := step_residue hx h₂ hr (local_residue p h)
  obtain ⟨l,_,gen,r⟩ := system_of_bound hd
  exact (chart p f).transfer lo l gen r

#print axioms parameter
end Prime

section Disk
open V
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)

theorem ambient_noetherian (K : Type*) [Field K] :
    IsNoetherianRing (MvPowerSeries V K) := Periodic.Series.finite_noetherian K V

theorem disk_system (K : Type*) [Field K] :
    Parameters (MvPowerSeries V K) (3+1) := by
  have h := Periodic.Series.ambient K V
  have e : Fintype.card V = 3+1 := by decide
  rwa [e] at h

theorem regularParameter (K : Type*) [Field K] : RegularParameter K := by
  letI := ambient_noetherian K
  letI : IsDomain (MvPowerSeries V K) := NoZeroDivisors.to_isDomain _
  exact Prime.parameter (disk_system K)

#print axioms ambient_noetherian
#print axioms regularParameter
end Disk
end HigherReconstruction.D5Contact.Formal.Geometry.Height


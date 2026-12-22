import HigherReconstruction.HSPair
import HigherReconstruction.HRSection

/-!
# An elementary regular-parameter theorem through dimension two, then punctured D₅
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open ResidueDual.Node.Sing
open scoped Classical
universe u
variable {S R : Type u} [CommRing S] [CommRing R] {p I : Ideal S}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800



namespace Prime
variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]

theorem open_parameter (h : Parameters S (3+1)) (p : Ideal S) (f : S) (hp : p.IsPrime)
    (hf : f ∈ p) (small : p < maximalIdeal S) (hn : ¬ At p (p^2) f) :
    RegularAt (Ideal.span {f}) p := by
  by_cases two : Two (Ideal.span {f}) p
  · letI := localPrime p (loc p)
    letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc p) p.primeCompl_le_nonZeroDivisors
    letI := noeth p.primeCompl
    have hx := (contracted p f).mpr hf
    have h₂ := mt (square p f).mp hn
    have ne : into p f ≠ 0 := fun e => h₂ (by rw [e];exact Ideal.zero_mem _)
    have hr : Function.Injective (fun y => into p f * y) := fun _ _ e => mul_left_cancel₀ ne e
    letI := quotient_local hx
    letI := isNoetherianRing_of_surjective _ _ _ (hyperplane hr).onto
    have b : Bound S (3+1) (S ⧸ maximalIdeal S) := by
      obtain ⟨l,e,g,w⟩ := h
      rw [←e]
      exact Depth.dimension l g w
    have hd := step_residue hx h₂ hr (drop_prime b p small)
    obtain ⟨l,len,gen,_⟩ := system_of_bound hd
    refine ⟨2,Flags.two hp two,?_,(chart p f).numerator_system l len gen⟩
    have nf : f ≠ 0 := fun z => ne (by rw [z,map_zero])
    exact fun flag => upper h p small nf (Flags.of_three flag le_rfl)
  · exact Flags.low hp (by rwa [Ideal.span_singleton_le_iff_mem]) (parameter h p f hp hf hn two) two

#print axioms open_parameter
end Prime

open Singular Section
variable {K : Type u} [Field K] [CharZero K]

theorem regular_off (c : K) {p : Ideal (Formal.S K)} (hp : p.IsPrime)
    (h : Local.equation c ≤ p) (off : ¬ RingHom.ker (singSection c) ≤ p) :
    RegularAt (Local.equation c) p := by
  letI := ambient_noetherian K
  letI : IsDomain (Formal.S K) := NoZeroDivisors.to_isDomain _
  have small : p < maximalIdeal (Formal.S K) := lt_of_le_not_ge (le_maximalIdeal hp.ne_top)
    (fun e => off ((Local.proper_section c).le.trans e))
  exact Prime.open_parameter (disk_system K) p _ hp (h (Ideal.subset_span (by simp))) small
    (mt (Local.parameter_failure c hp h).mp off)

#print axioms regular_off

end HigherReconstruction.D5Contact.Formal.Geometry.Height


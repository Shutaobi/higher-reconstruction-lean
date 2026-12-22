import HigherReconstruction.FKSupport
import HigherReconstruction.D5GeoSerre

/-!
# Local membership at a prime as actual ideal extension
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable (p : Ideal S) [p.IsPrime]

abbrev into : S →+* loc p := algebraMap S (loc p)

theorem mem (I : Ideal S) (g : S) :
    into p g ∈ I.map (into p) ↔ At p I g := by
  constructor
  · let t := IsLocalizedModule.mapExtendScalars p.primeCompl (Algebra.linearMap S (loc p))
      (LocalizedModule.mkLinearMap p.primeCompl (S ⧸ I)) (loc p) I.mkQ
    have ht (x : S) : t (into p x) = LocalizedModule.mk (I.mkQ x) 1 :=
      IsLocalizedModule.map_apply p.primeCompl (Algebra.linearMap S (loc p))
        (LocalizedModule.mkLinearMap p.primeCompl (S ⧸ I)) I.mkQ x
    have hl : I.map (into p) ≤ LinearMap.ker t := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change t (into p x) = 0
      rw [ht,show I.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero I).mpr hx,
        LocalizedModule.zero_mk]
    intro h
    have hz : t (into p g) = 0 := hl h
    rw [ht,←LocalizedModule.zero_mk (1:p.primeCompl),LocalizedModule.mk_eq] at hz
    obtain ⟨s,hs⟩ := hz
    rw [one_smul,smul_zero,smul_zero] at hs
    refine ⟨s,s.property,(Submodule.Quotient.mk_eq_zero I).mp ?_⟩
    change (s:S) • I.mkQ g = 0 at hs
    rwa [←map_smul,smul_eq_mul] at hs
  · rintro ⟨s,hs,he⟩
    have hm : into p (s*g) ∈ I.map (into p) := Ideal.mem_map_of_mem _ he
    obtain ⟨z,hz⟩ := (IsLocalization.map_units (loc p) (⟨s,hs⟩ : p.primeCompl)).exists_left_inv
    change z * into p s = 1 at hz
    have h := (I.map (into p)).mul_mem_left z hm
    rwa [map_mul,←mul_assoc,hz,one_mul] at h

variable [IsLocalRing (loc p)]

theorem contracted (g : S) : into p g ∈ maximalIdeal (loc p) ↔ g ∈ p := by
  constructor
  · exact fun h => by
      by_contra hn
      exact h (IsLocalization.map_units (loc p) (⟨g,hn⟩ : p.primeCompl))
  · intro h
    rw [←reduce_ker,LinearMap.mem_ker]
    change reduce p (algebraMap S (loc p) g) = 0
    rw [reduce_apply,show p.mkQ g = 0 from (Submodule.Quotient.mk_eq_zero p).mpr h,
      LocalizedModule.zero_mk]

theorem extended : p.map (into p) = maximalIdeal (loc p) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun _ h => (contracted p _).mpr h
  refine comap_reflect p.primeCompl _ _ (fun x h => ?_)
  exact Ideal.mem_map_of_mem _ ((contracted p x).mp h)

theorem square (g : S) :
    into p g ∈ maximalIdeal (loc p) * maximalIdeal (loc p) ↔ At p (p^2) g := by
  rw [←mem,Ideal.map_pow,extended,pow_two]

#print axioms mem
#print axioms square
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height


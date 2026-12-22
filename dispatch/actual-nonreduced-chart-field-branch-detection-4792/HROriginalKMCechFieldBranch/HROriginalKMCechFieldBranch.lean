import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Field-valued reads factor through one of a finite family of
surjective branches when their simultaneous kernel is nil.
Separately, vanishing of all actual residue-field reads detects
nilpotence in the unreduced ring. -/
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.HROriginalKMCechFieldBranch
universe u v
variable {A : Type u} [CommRing A]

theorem finiteBranch_field_factor {I : Type v} [Fintype I] {B : I → Type u} [∀ j, CommRing (B j)]
    (f : ∀ j, A →+* B j) (hf : ∀ j, Function.Surjective (f j))
    (hnil : ∀ a, (∀ j, f j a = 0) → IsNilpotent a) {F : Type u} [Field F] (m : A →+* F) :
    ∃ (j : I) (g : B j →+* F), g.comp (f j) = m := by
  classical
  let k : I → Ideal A := fun j => RingHom.ker (f j)
  have hle : Finset.univ.inf k ≤ RingHom.ker m := by
    intro a ha
    have hz (j : I) : f j a = 0 := by
      have hj : (Finset.univ : Finset I).inf k ≤ k j := Finset.inf_le (Finset.mem_univ j)
      exact RingHom.mem_ker.mp (hj ha)
    obtain ⟨n,hn⟩ := (hnil a hz).map m
    exact RingHom.mem_ker.mpr (pow_eq_zero hn)
  have hp : (RingHom.ker m).IsPrime := RingHom.ker_isPrime m
  obtain ⟨j,_,hj⟩ := (hp.inf_le').mp hle
  exact ⟨j,(f j).liftOfSurjective (hf j) ⟨m,hj⟩,(f j).liftOfRightInverse_comp (Function.surjInv (hf j)) (Function.rightInverse_surjInv (hf j)) ⟨m,hj⟩⟩

theorem nilpotent_of_all_residue_tests (x : A)
    (h : ∀ p : PrimeSpectrum A, algebraMap A p.asIdeal.ResidueField x = 0) :
    IsNilpotent x := by
  have hx : x ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf]
    have hs : Ideal.span {x} ≤ sInf {I : Ideal A | ⊥ ≤ I ∧ I.IsPrime} := by
      apply le_sInf
      intro I hI
      apply Ideal.span_le.mpr
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      let p : PrimeSpectrum A := ⟨I,hI.2⟩
      letI : p.asIdeal.IsPrime := p.isPrime
      have hp : x ∈ RingHom.ker (algebraMap A p.asIdeal.ResidueField) := RingHom.mem_ker.mpr (h p)
      rwa [Ideal.ker_algebraMap_residueField p.asIdeal] at hp
    exact hs (Ideal.subset_span (Set.mem_singleton x))
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,by simpa only [Ideal.mem_bot] using hn⟩

#print axioms finiteBranch_field_factor
#print axioms nilpotent_of_all_residue_tests
end HigherReconstruction.HROriginalKMCechFieldBranch

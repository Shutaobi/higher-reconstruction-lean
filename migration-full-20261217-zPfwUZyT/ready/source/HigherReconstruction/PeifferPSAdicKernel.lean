import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # Exact finite projections of a Noetherian completion

The kernel of projection to A/Iⁿ is precisely the nth power of
the extended ideal. The only finiteness argument uses exactness
of completion and the surjection from scalar-extended finite modules.
-/
noncomputable section
namespace HigherReconstruction.SeriesRing.Completion
open AdicCompletion
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def extended : Ideal (AdicCompletion I A) :=
  I.map (algebraMap A (AdicCompletion I A))

theorem included (J : Ideal A) [Module.Finite A J] (x : AdicCompletion I J) :
    AdicCompletion.map I J.subtype x ∈ J.map (algebraMap A (AdicCompletion I A)) := by
  obtain ⟨z,rfl⟩ := ofTensorProduct_surjective_of_finite I J x
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [_root_.map_zero,_root_.map_zero]
    exact Ideal.zero_mem _
  | add _ _ h g =>
    rw [map_add,map_add]
    exact Ideal.add_mem _ h g
  | tmul a x =>
    rw [ofTensorProduct_tmul,map_smul]
    exact Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem _ x.property)

theorem sent_to_zero (n : ℕ) (x : AdicCompletion I A) (h : evalₐ I n x=0) :
    AdicCompletion.map I (I^n).mkQ x=0 := by
  obtain ⟨f,rfl⟩ := mk_surjective I A x
  rw [map_mk]
  apply mk_zero_of
  refine ⟨n,fun m hm => ⟨m,le_rfl,m,le_rfl,?_⟩⟩
  have e : Ideal.Quotient.mk (I^n) (f n)=0 := (evalₐ_mk I n f).symm.trans h
  have g : f m ∈ I^n := Ideal.Quotient.eq_zero_iff_mem.mp
    ((AdicCompletion.Ideal.mk_eq_mk I hm f).trans e)
  have z : (I^n).mkQ (f m)=0 := (Submodule.Quotient.mk_eq_zero _).mpr g
  change (I^n).mkQ (f m) ∈ _
  rw [z]
  exact Submodule.zero_mem _

theorem power_le (n : ℕ) : extended I ^ n ≤ RingHom.ker (evalₐ I n) := by
  rw [extended,←Ideal.map_pow]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change evalₐ I n ((algebraMap A (AdicCompletion I A)) x) = 0
  rw [AlgHom.commutes,Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

variable [IsNoetherianRing A]

theorem ker_eq (n : ℕ) : RingHom.ker (evalₐ I n) = extended I ^ n := by
  refine le_antisymm ?_ (power_le I n)
  intro x hx
  have h := AdicCompletion.map_exact (I:=I) (Submodule.subtype_injective (I^n))
    (LinearMap.exact_subtype_mkQ (I^n)) (Submodule.mkQ_surjective (I^n))
  obtain ⟨y,rfl⟩ := (h x).mp (sent_to_zero I n x hx)
  rw [extended,←Ideal.map_pow]
  exact included I (I^n) y

#print axioms ker_eq
end HigherReconstruction.SeriesRing.Completion


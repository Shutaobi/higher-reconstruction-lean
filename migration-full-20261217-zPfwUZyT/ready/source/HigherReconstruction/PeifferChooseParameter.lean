import HigherReconstruction.PeifferPrimeAvoid
import HigherReconstruction.PeifferGeometricParameter
import HigherReconstruction.CompletedBarFiniteModuleJets
import HigherReconstruction.CompletedBarFiniteRingJets

/-! # A k-finite fibre from the support bound

For a module-finite T-algebra A, the ideal cutting out its support is
the kernel of T→A. A punctured-support avoidance parameter gives a
quotient of a genuine finite jet. No prior chosen t is required.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open IsLocalRing CompletedBarAdicTower CompletedBarFiniteModuleJets CompletedBarFiniteRingJets
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T A]


def supportIdeal (T A : Type u) [CommRing T] [Ring A] [Algebra T A] : Ideal T :=
  RingHom.ker (algebraMap T A)

omit [Algebra k A] [Algebra k T] [IsScalarTower k T A] [IsLocalRing T]
  [IsNoetherianRing T] [Module.Finite T A] in
theorem supportIdeal_mem (c : T) :
    c ∈ supportIdeal T A ↔ ∀ x : A, c • x = 0 := by
  change algebraMap T A c = 0 ↔ _
  constructor
  · intro h x
    rw [Algebra.smul_def,h,zero_mul]
  · intro h
    simpa [Algebra.smul_def] using h 1

theorem fibre_from_power {t : T} {n : ℕ}
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (h : maximalIdeal T ^ n ≤ supportIdeal T A ⊔ Ideal.span {t}) :
    Module.Finite k (A ⧸ fibre k A t) := by
  let I := maximalIdeal T
  let N := LinearMap.range (LinearMap.lsmul T A t)
  haveI : Module.Finite k (T ⧸ I) := Module.Finite.of_surjective (Algebra.linearMap k _) res
  haveI : Module.Finite k (T ⧸ I^n) := finite_ring_jets I n
  haveI : Module.Finite k (ModuleQuot T A I n) := finite_dimensional_module_quotient k T A I n
  have hN : ModulePower T A I n ≤ N := by
    apply Submodule.smul_le.mpr
    intro r hr x _
    obtain ⟨c,hc,d,hd,e⟩ := Submodule.mem_sup.mp (h hr)
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hd
    rw [← e,add_smul,(supportIdeal_mem c).mp hc x,zero_add,mul_smul]
    exact ⟨v • x,rfl⟩
  let f := (Submodule.factor hN).restrictScalars k
  refine Module.Finite.of_surjective f ?_
  intro z
  obtain ⟨x,rfl⟩ := N.mkQ_surjective z
  exact ⟨(ModulePower T A I n).mkQ x,rfl⟩

structure ParameterChoice (k T A : Type u) [Field k] [CommRing T] [Ring A]
    [Algebra k A] [Algebra k T] [Algebra T A] [IsScalarTower k T A] [IsLocalRing T] where
  t : T
  ht : t ∈ maximalIdeal T
  closed : Module.Finite k (A ⧸ fibre k A t)

def chooseParameter (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (dim : DimOne (supportIdeal T A)) : ParameterChoice k T A :=
  let e := parameter_exists _ dim
  ⟨Classical.choose e, (Classical.choose_spec e).1,
    fibre_from_power res (Classical.choose_spec (Classical.choose_spec e).2)⟩

#print axioms fibre_from_power
#print axioms chooseParameter
end HigherReconstruction.ResidueDual.Series

